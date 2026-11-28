import ShiftedAuction.RegularLevels
import ShiftedAuction.WeightIntegrals
import ShiftedAuction.MeasurableStream
import ShiftedAuction.StreamRegularity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Recover the joint field from measurable difference quotients. Only
winner levels on finitely many lines are discarded. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory OuterField Filter Menu
open scoped Topology

private theorem measurable_partial {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ → ℝ} {a : X → ℝ}
    (hm : ∀ t : ℝ, Measurable (fun x => f x (a x+t)))
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ (f x) (a x)) :
    AEStronglyMeasurable (fun x => deriv (f x) (a x)) μ := by
  let d (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have h₀ : Measurable (fun x => f x (a x)) := by simpa using hm 0
  have ha : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by change 0 < 1/((n:ℝ)+1); positivity⟩
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x => (d n)⁻¹ * (f x (a x+d n)-f x (a x)))
    (fun n => (measurable_const.mul ((hm (d n)).sub h₀)).aestronglyMeasurable)
  filter_upwards [hd] with x hx
  exact hx.hasDerivAt.tendsto_slope_zero_right.comp ha

theorem raw_field_measurable {w : ℝ → ℝ} (hm : Measurable w)
    (hd : ∀ s, 0 < s → s ∉ interiorKnots → DifferentiableAt ℝ w s) :
    AEStronglyMeasurable (fun p : Profile => field w (bidPoint p.1) (bidPoint p.2)) volume := by
  let H (p : Profile) := bidPoint p.1
  let L (p : Profile) := bidPoint p.2
  have hH : Measurable H := by unfold H bidPoint; fun_prop
  have hL : Measurable L := by unfold L bidPoint; fun_prop
  have hreg : ∀ᵐ p : Profile, DifferentiableAt ℝ (fun q => stream w q (L p)) (H p) := by
    filter_upwards [ae_profile_avoid_levels (insert 0 (insert 1 (insert 2 interiorKnots)))] with p hp
    have hh := hp.1
    simp only [Finset.mem_insert,not_or] at hh
    have hs : 0 < total p.1 := lt_of_le_of_ne
      (by unfold total; linarith [p.1.1.property.1,p.1.2.property.1]) (Ne.symm hh.1)
    have hs' : total p.1 < 2 := lt_of_le_of_ne
      (by unfold total; linarith [p.1.1.property.2,p.1.2.property.2]) hh.2.2.1
    have h₅ : total p.1 ≠ 1/5 := fun he => hh.2.2.2 (by rw [he]; simp [interiorKnots])
    exact stream_regular hs hs' hh.2.1 h₅
      (hd _ hs hh.2.2.2)
  have hy : AEStronglyMeasurable (fun p => deriv (fun t => stream w ((H p).1,t) (L p)) (H p).2)
      volume := by
    apply measurable_partial (f := fun p t => stream w ((H p).1,t) (L p)) (a := fun p => (H p).2)
      (fun t => measurable_stream hm (hH.fst.prodMk (hH.snd.add measurable_const)) hL)
    filter_upwards [hreg] with p hp
    exact hp.comp (H p).2 (show DifferentiableAt ℝ (fun t : ℝ => ((H p).1,t)) (H p).2 by fun_prop)
  have hx : AEStronglyMeasurable (fun p => deriv (fun t => stream w (t,(H p).2) (L p)) (H p).1)
      volume := by
    apply measurable_partial (f := fun p t => stream w (t,(H p).2) (L p)) (a := fun p => (H p).1)
      (fun t => measurable_stream hm ((hH.fst.add measurable_const).prodMk hH.snd) hL)
    filter_upwards [hreg] with p hp
    exact hp.comp (H p).1 (show DifferentiableAt ℝ (fun t : ℝ => (t,(H p).2)) (H p).1 by fun_prop)
  have base (g : Profile → ℝ) (hg : Measurable g) :
      AEStronglyMeasurable (fun p => 3*g p/2-1/2) volume :=
    (show Measurable (fun p => 3*g p/2-1/2) by fun_prop).aestronglyMeasurable
  exact ((base _ hH.fst).sub hy).prodMk ((base _ hH.snd).add hx)

theorem mustSellField_measurable :
    AEStronglyMeasurable (fun p : Profile => mustSellField p.1 p.2) volume :=
  raw_field_measurable tableWeight_measurable fun _ _ hk => table_differentiable_regular hk

theorem reserveField_measurable (c : ℝ) :
    AEStronglyMeasurable (fun p : Profile => reserveField c p.1 p.2) volume := by
  have ht (g : Profile → Bid) (hg : Measurable g) : Measurable (fun p => total (g p)) := by
    unfold total; fun_prop
  have hw := raw_field_measurable outerWeight_measurable fun _ hs hk => weight_differentiable_off_knots hs hk
  apply AEStronglyMeasurable.piecewise (s := {p : Profile | total p.1 ≤ interfaceLevel})
    (measurableSet_le (ht _ measurable_fst) measurable_const).nullMeasurableSet _ hw.restrict
  apply Measurable.aestronglyMeasurable
  unfold Boundary.cornerField Boundary.upperStream Boundary.centralStream Boundary.lowerStream
    Boundary.streamSlope Boundary.side Boundary.center total
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem bundlePart_measurable (r : Option ℝ) {S : Bid → Bid → Allocation}
    (hS : AEStronglyMeasurable (fun p : Profile => S p.1 p.2) volume) :
    AEStronglyMeasurable (bundlePart r S) volume := by
  let g := hS.mk (fun p : Profile => S p.1 p.2)
  let f (o : Option Sale) (p : Profile) : Allocation := match o with
    | some .bundle₁ => g p
    | some .bundle₂ => g p.swap
    | _ => (0,0)
  have hg : Measurable g := hS.stronglyMeasurable_mk.measurable
  have hm : Measurable (fun p => f (winner r p) p) := by
    apply measurable_winner_branches
    intro o
    cases o with
    | none => exact measurable_const
    | some a => cases a <;> first | exact hg | exact hg.comp measurable_swap | exact measurable_const
  have h₁ : ∀ᵐ p : Profile, S p.1 p.2 = g p := hS.ae_eq_mk
  have h₂ : ∀ᵐ p : Profile, S p.2 p.1 = g p.swap :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Bid)) (ν := volume)).quasiMeasurePreserving.tendsto_ae h₁
  apply hm.aestronglyMeasurable.congr
  filter_upwards [h₁,h₂] with p h₁ h₂
  cases ho : winner r p with
  | none => simp [f,bundlePart,ho]
  | some a => cases a <;> simp [f,bundlePart,ho,h₁,h₂]

end ShiftedAuction
