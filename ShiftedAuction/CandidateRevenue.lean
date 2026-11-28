import ShiftedAuction.Mechanism
import ShiftedAuction.UniformDifference
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Direct decomposition of actual must-sell payments into expectations of differences. -/

open MeasureTheory Set
namespace ShiftedAuction
noncomputable section
open Menu Sale

def difference (p : Profile) : ℝ × ℝ :=
  ((p.1.1 : ℝ) - p.2.1, (p.1.2 : ℝ) - p.2.2)

def psi (v : ℝ × ℝ) : ℝ :=
  max (max (v.1 + v.2) 0) (max (v.1 - 1/3) (v.2 - 1/3))

def splitFee : Sale → ℝ
  | split₁₂ | split₂₁ => 1/3
  | _ => 0

theorem soldMax_sub_opponent (p : Profile) : soldMax p - total p.2 = psi (difference p) := by
  unfold soldMax bundleMax splitMax psi
  simp only [← max_sub_sub_right, soldScore, total, difference, sub_self]
  congr 2 <;> ring

theorem candidate_payment_sum (c : ℝ) (p : Profile) :
    (candidate c none).t₁ p + (candidate c none).t₂ p =
      2*c + total p.1 - psi (difference p) + splitFee (soldWinner p) := by
  rw [← soldMax_sub_opponent, ← soldWinner_score]
  change price₁ c none p.2 (some (soldWinner p)) + price₂ c none p.1 (some (soldWinner p)) = _
  cases soldWinner p <;> simp [price₁, price₂, soldScore, outside, total, splitFee] <;> ring

theorem integral_coordinate : (∫ x : Coordinate, (x:ℝ)) = 1/2 := by
  rw [integral_subtype measurableSet_Icc (fun x : ℝ => x), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num), integral_id]
  norm_num

private theorem integrable_cont {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [CompactSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_total : (∫ y : Bid, total y) = 1 := by
  change (∫ y : Bid, (y.1:ℝ) + (y.2:ℝ) ∂(volume : Measure Coordinate).prod volume) = _
  rw [integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    integral_fun_fst (fun x : Coordinate => (x:ℝ)), integral_fun_snd (fun x : Coordinate => (x:ℝ))]
  simp [integral_coordinate]
  norm_num

theorem mustSell_revenue_expectation (c : ℝ) :
    (candidate c none).revenue =
      2*c + 1 - (∫ p : Profile, psi (difference p)) + ∫ p : Profile, splitFee (soldWinner p) := by
  have ht : Integrable (fun p : Profile => total p.1) volume :=
    integrable_cont (by unfold total; fun_prop)
  have hψ : Integrable (fun p : Profile => psi (difference p)) volume :=
    integrable_cont (by unfold psi difference; fun_prop)
  have hf : Integrable (fun p : Profile => splitFee (soldWinner p)) volume :=
    integrable_winner_branches none (fun o _ => o.elim 0 splitFee) (fun _ => integrable_const _)
  have H : (∫ p : Profile, total p.1) = 1 := by
    change (∫ p, total p.1 ∂(volume : Measure Bid).prod volume) = _
    simp [integral_fun_fst, integral_total]
  unfold Mechanism.revenue
  simp_rw [candidate_payment_sum]
  have hc : Integrable (fun _ : Profile => 2*c) volume := integrable_const _
  have hsum : Integrable (fun p : Profile => 2*c + total p.1) volume := hc.add ht
  have hdiff : Integrable (fun p : Profile => 2*c + total p.1 - psi (difference p)) volume :=
    hsum.sub hψ
  rw [integral_add hdiff hf, integral_sub hsum hψ, integral_add hc ht, H]
  simp

/-- Positive part of the two sums, plus the two disjoint split improvements. -/
theorem psi_decomposition (v : ℝ × ℝ) :
    psi v = max (v.1 + v.2) 0
      + min (max (v.1-1/3) 0) (max (-v.2-1/3) 0)
      + min (max (v.2-1/3) 0) (max (-v.1-1/3) 0) := by
  unfold psi
  grind

def splitRegion (p : Profile) : Prop :=
  let v := difference p
  (1/3 < v.1 ∧ v.2 < -1/3) ∨ (1/3 < v.2 ∧ v.1 < -1/3)

instance (p : Profile) : Decidable (splitRegion p) := by unfold splitRegion; infer_instance

/-- Ties go to bundles, so the two strict inequalities characterize the split exactly. -/
theorem splitFee_eq_indicator (p : Profile) :
    splitFee (soldWinner p) = if splitRegion p then 1/3 else 0 := by
  classical
  unfold soldWinner splitRegion splitMax bundleMax
  simp only [soldScore, total, difference]
  grind [splitFee]

theorem integral_splitFee :
    (∫ p : Profile, splitFee (soldWinner p)) = (1/3) * (1-1/3)^4 / 2 := by
  let a : ℝ := 1/3
  let S := regroup ⁻¹' (positiveGap a ×ˢ negativeGap a)
  let T := regroup ⁻¹' (negativeGap a ×ˢ positiveGap a)
  have hS : MeasurableSet S := measurePreserving_regroup.measurable
    ((measurableSet_positiveGap a).prod (measurableSet_negativeGap a))
  have hT : MeasurableSet T := measurePreserving_regroup.measurable
    ((measurableSet_negativeGap a).prod (measurableSet_positiveGap a))
  have hST : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have h₁ := hp.1
    have h₂ := hq.1
    change 1/3 < (p.1.1:ℝ)-p.2.1 at h₁
    change 1/3 < (p.2.1:ℝ)-p.1.1 at h₂
    linarith
  have hfee : (fun p : Profile => splitFee (soldWinner p)) = (S ∪ T).indicator (fun _ => a) := by
    funext p
    rw [splitFee_eq_indicator]
    have hs : splitRegion p ↔ p ∈ S ∪ T := by
      unfold splitRegion difference
      change ((1/3 < (p.1.1:ℝ)-p.2.1 ∧ (p.1.2:ℝ)-p.2.2 < -1/3) ∨
        (1/3 < (p.1.2:ℝ)-p.2.2 ∧ (p.1.1:ℝ)-p.2.1 < -1/3)) ↔
        (1/3 < (p.1.1:ℝ)-p.2.1 ∧ 1/3 < (p.2.2:ℝ)-p.1.2) ∨
        (1/3 < (p.2.1:ℝ)-p.1.1 ∧ 1/3 < (p.1.2:ℝ)-p.2.2)
      grind
    by_cases h : splitRegion p
    · simp [h, hs.mp h, a]
    · simp [h, mt hs.mpr h]
  have hm := opposite_gaps_mass (t := a) (by norm_num [a, Set.mem_Icc])
  rw [hfee, integral_indicator_const _ (hS.union hT), measureReal_union hST hT, hm.1, hm.2]
  simp only [smul_eq_mul, a]
  ring

def splitGain (a : ℝ) (reversed : Bool) (p : Profile) : ℝ :=
  let v := difference p
  if reversed then min (max (v.2-a) 0) (max (-v.1-a) 0)
  else min (max (v.1-a) 0) (max (-v.2-a) 0)

theorem splitGain_expectation {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (b : Bool) :
    (∫ p : Profile, splitGain a b p) = ∫ t in (0:ℝ)..(1-a), (1-(a+t))^4/4 := by
  have hcont : Continuous (splitGain a b) := by
    cases b <;> change Continuous (fun p => splitGain a _ p) <;>
      simp only [splitGain, difference, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hnn : 0 ≤ᵐ[volume] splitGain a b := by
    apply Filter.Eventually.of_forall
    intro p
    cases b <;> exact le_min (le_max_right _ _) (le_max_right _ _)
  rw [(integrable_cont hcont).integral_eq_integral_meas_lt hnn,
    intervalIntegral.integral_of_le (sub_nonneg.mpr ha.2)]
  let F := fun t : ℝ => volume.real {p : Profile | t < splitGain a b p}
  calc
    (∫ t in Ioi 0, F t) = ∫ t in Ioc 0 (1-a), F t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hx => hx.1)
      intro t ht
      have hu : 1-a < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)
      have hemp : {p : Profile | t < splitGain a b p} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p
        have H₁ := p.1.1.property
        have H₂ := p.1.2.property
        have H₃ := p.2.1.property
        have H₄ := p.2.2.property
        change ¬t < splitGain a b p
        have hzero : 0 ≤ 1-a := sub_nonneg.mpr ha.2
        cases b <;> simp [splitGain, difference] <;> grind [Set.mem_Icc]
      simp [F, hemp]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have hats : a+t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1,ht.1], by linarith [ht.2]⟩
      have H := opposite_gaps_mass hats
      have hpos : 0 < t := ht.1
      cases b with
      | false =>
        convert H.1 using 2
        ext p
        change t < min (max (((p.1.1:ℝ)-p.2.1)-a) 0) (max (-((p.1.2:ℝ)-p.2.2)-a) 0) ↔
          a+t < (p.1.1:ℝ)-p.2.1 ∧ a+t < (p.2.2:ℝ)-p.1.2
        grind
      | true =>
        convert H.2 using 2
        ext p
        change t < min (max (((p.1.2:ℝ)-p.2.2)-a) 0) (max (-((p.1.1:ℝ)-p.2.1)-a) 0) ↔
          a+t < (p.2.1:ℝ)-p.1.1 ∧ a+t < (p.1.2:ℝ)-p.2.2
        grind

end
end ShiftedAuction
