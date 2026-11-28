import ShiftedAuction.ReservePayment
import ShiftedAuction.SumDistribution
import ShiftedAuction.Main

noncomputable section
open MeasureTheory Set
namespace ShiftedAuction
open Menu

private theorem compactIntegral {α : Type*} [MeasureSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [CompactSpace α] [IsFiniteMeasure (volume : Measure α)]
    {f : α → ℝ} (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem shortfall {α : Type*} [MeasureSpace α] {f : α → ℝ} {e d : ℝ} (n : ℕ)
    (he : 0 ≤ e) (hf : ∀ x, 0 ≤ f x) (hint : Integrable (fun x => gap e (f x)) volume)
    (hcdf : ∀ v ∈ Icc 0 e, volume.real {p : α | f p < v} = v^n/d) :
    (∫ p : α, gap e (f p)) = e^(n+1)/(n+1)/d := by
  have hnn : 0 ≤ᵐ[volume] (fun x => gap e (f x)) :=
    Filter.Eventually.of_forall fun _ => le_max_right _ _
  let F := fun t : ℝ => volume.real {p : α | t < gap e (f p)}
  calc
    _ = ∫ t in Ioi 0, F t := hint.integral_eq_integral_meas_lt hnn
    _ = ∫ t in Ioc 0 e, F t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hx => hx.1)
      intro t ht
      have hgt : e < t := lt_of_not_ge fun h => ht.2 ⟨ht.1,h⟩
      have hempty : {p : α | t < gap e (f p)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p
        change ¬t < max (e-f p) 0
        exact not_lt.mpr (max_le (by linarith [hf p]) ht.1.le)
      simp [F,hempty]
    _ = ∫ t in Ioc 0 e, (e-t)^n/d := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have hset : {p : α | t < gap e (f p)} = {p | f p < e-t} := by
        ext p
        change t < max (e-f p) 0 ↔ f p < e-t
        have := ht.1
        grind
      change volume.real {p : α | t < gap e (f p)} = _
      rw [hset]
      exact hcdf _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1.le⟩
    _ = _ := by
      rw [← intervalIntegral.integral_of_le he, intervalIntegral.integral_div]
      have H := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=e) (fun x : ℝ => x^n) e
      rw [H, integral_pow]
      simp

theorem gap_expectation {e : ℝ} (he : e ∈ Icc 0 1) :
    (∫ y : Bid, gap e (total y)) = e^3/6 := by
  have H := shortfall (f:=total) (d:=2) 2 he.1
    (fun y => add_nonneg y.1.property.1 y.2.property.1)
    (compactIntegral (by unfold gap total; fun_prop))
    (fun v hv => total_lt_low ⟨hv.1,hv.2.trans he.2⟩)
  simpa only [Nat.reduceAdd, Nat.cast_ofNat] using (H.trans (by ring))

theorem joint_gap_expectation {e : ℝ} (he : e ∈ Icc 0 1) :
    (∫ p : Profile, gap e (max (total p.1) (total p.2))) = e^5/20 := by
  let f := fun p : Profile => max (total p.1) (total p.2)
  have hF (v : ℝ) (hv : v ∈ Icc 0 e) : volume.real {p | f p < v} = v^4/4 := by
    let E := {y : Bid | total y < v}
    have hs : {p | f p < v} = E ×ˢ E := by
      ext p
      change max (total p.1) (total p.2) < v ↔ total p.1 < v ∧ total p.2 < v
      exact max_lt_iff
    rw [hs]
    change ((volume : Measure Bid).prod volume).real (E ×ˢ E) = _
    rw [measureReal_prod_prod]
    have hvol : volume.real E = v^2/2 := total_lt_low ⟨hv.1,hv.2.trans he.2⟩
    rw [hvol]
    ring
  have H := shortfall (f:=f) 4 he.1
    (fun p => le_max_of_le_left (add_nonneg p.1.1.property.1 p.1.2.property.1))
    (compactIntegral (by dsimp [f,gap,total]; fun_prop)) hF
  calc _ = _ := H
       _ = _ := by norm_num; ring

theorem lowPair_mass {e : ℝ} (he : e ∈ Icc 0 1) : volume.real (lowPair e) = e^4/4 := by
  let E := {y : Bid | total y ≤ e}
  change ((volume : Measure Bid).prod volume).real (E ×ˢ E) = _
  rw [measureReal_prod_prod]
  have hvol : volume.real E = e^2/2 := total_le_low he
  rw [hvol]
  ring

theorem reserve_revenue_increment (c : ℝ) {e : ℝ} (h₀ : 0 ≤ e) (he : e ≤ 1/3) :
    (candidate c (some e)).revenue - (candidate c none).revenue =
      e^3/3 - (2*c+e)*e^4/4 - e^5/20 := by
  let m := candidate c (some e)
  let m₀ := candidate c none
  let g₁ := fun p : Profile => gap e (total p.1)
  let g₂ := fun p : Profile => gap e (total p.2)
  let gmax := fun p : Profile => gap e (max (total p.1) (total p.2))
  let cost := fun p : Profile => (2*c+e)*(lowPair e).indicator (fun _ => (1:ℝ)) p
  have hint {r : Option ℝ} : Integrable (fun p => (candidate c r).t₁ p + (candidate c r).t₂ p) volume :=
    (candidate_regular c r).2.2.2.2.1.add (candidate_regular c r).2.2.2.2.2
  have hg₁ : Integrable g₁ volume := compactIntegral (by dsimp [g₁,gap,total]; fun_prop)
  have hg₂ : Integrable g₂ volume := compactIntegral (by dsimp [g₂,gap,total]; fun_prop)
  have hgmax : Integrable gmax volume := compactIntegral (by dsimp [gmax,gap,total]; fun_prop)
  have hE : MeasurableSet {y : Bid | total y ≤ e} :=
    measurableSet_le (by unfold total; fun_prop) measurable_const
  have hL : MeasurableSet (lowPair e) := hE.prod hE
  have hcost : Integrable cost volume := ((integrable_const (1:ℝ)).indicator hL).const_mul _
  have hpair : Integrable (fun p => g₁ p + g₂ p) volume := hg₁.add hg₂
  have hminus : Integrable (fun p => g₁ p + g₂ p - cost p) volume := hpair.sub hcost
  have hI : e ∈ Icc (0:ℝ) 1 := ⟨h₀,by linarith⟩
  have F₁ : (∫ p : Profile, g₁ p) = e^3/6 := by
    change (∫ p, gap e (total p.1) ∂(volume : Measure Bid).prod volume) = _
    rw [integral_fun_fst (fun y : Bid => gap e (total y))]
    simp [gap_expectation hI]
  have F₂ : (∫ p : Profile, g₂ p) = e^3/6 := by
    change (∫ p, gap e (total p.2) ∂(volume : Measure Bid).prod volume) = _
    rw [integral_fun_snd (fun y : Bid => gap e (total y))]
    simp [gap_expectation hI]
  have FC : (∫ p : Profile, cost p) = (2*c+e)*(e^4/4) := by
    dsimp only [cost]
    rw [integral_const_mul]
    change (2*c+e)*(∫ p : Profile, (lowPair e).indicator (1 : Profile → ℝ) p) = _
    rw [integral_indicator_one hL, lowPair_mass hI]
  unfold Mechanism.revenue
  rw [← integral_sub (hint (r:=some e)) (hint (r:=none))]
  calc
    _ = ∫ p : Profile, g₁ p + g₂ p - cost p - gmax p :=
      integral_congr_ae (Filter.Eventually.of_forall (reserve_payment_difference c he))
    _ = _ := by
      rw [integral_sub hminus hgmax, integral_sub hpair hcost, integral_add hg₁ hg₂, F₁, F₂, FC,
        show (∫ p : Profile, gmax p) = e^5/20 from joint_gap_expectation hI]
      ring

theorem mstar_revenue {c : ℝ} (hc : 5/4 ≤ c) :
    (mstar c).revenue = 2*c + 637/810 + (reserve c)^3/12 + 3*(reserve c)^5/40 := by
  have H := reserve_revenue_increment c (reserve_pos c).le (reserve_le_third hc)
  rw [mustSell_candidate_revenue] at H
  change (candidate c (some (reserve c))).revenue = _
  linarith only [H, RevenueValues.reserve_gain (reserve_quadratic c)]

end ShiftedAuction
