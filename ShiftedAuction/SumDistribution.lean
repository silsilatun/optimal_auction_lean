import ShiftedAuction.CandidateRevenue
import ShiftedAuction.RevenueValues

/-! The triangular distribution of a bidder's total and the actual four-outcome revenue. -/

open MeasureTheory Set
namespace ShiftedAuction
noncomputable section
open Menu

theorem total_level_null (t : ℝ) : volume {p : Bid | total p = t} = 0 := by
  let L := {p : Bid | total p = t}
  have hL : MeasurableSet L :=
    (isClosed_eq (show Continuous total by unfold total; fun_prop) (continuous_const (y := t))).measurableSet
  change ((volume : Measure Coordinate).prod volume) L = 0
  rw [Measure.prod_apply hL]
  have h (x : Coordinate) : volume (Prod.mk x ⁻¹' L) = 0 := by
    apply Set.Countable.measure_zero
    apply Set.Subsingleton.countable
    intro y hy z hz
    apply Subtype.ext
    change (x:ℝ) + y = t at hy
    change (x:ℝ) + z = t at hz
    linarith
  simp_rw [h]
  simp

private theorem reflectSecond_preserves :
    MeasurePreserving (Prod.map (@id Coordinate) unitInterval.symm) volume volume :=
  (MeasurePreserving.id (volume : Measure Coordinate)).prod unitInterval.measurePreserving_symm

theorem total_lt_low {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    volume.real {p : Bid | total p < t} = t^2/2 := by
  have h : {p : Bid | total p < t} =
      Prod.map (@id Coordinate) unitInterval.symm ⁻¹' negativeGap (1-t) := by
    ext p
    change (p.1:ℝ) + p.2 < t ↔ 1-t < (1-(p.2:ℝ)) - p.1
    constructor <;> intro h <;> linarith
  have hneg := measurableSet_negativeGap (1-t)
  have hpos := measurableSet_positiveGap (1-t)
  have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [h, reflectSecond_preserves.measureReal_preimage hneg.nullMeasurableSet]
  have hn : volume.real (negativeGap (1-t)) = volume.real (positiveGap (1-t)) :=
    Measure.measurePreserving_swap.measureReal_preimage hpos.nullMeasurableSet
  rw [hn, show volume.real (positiveGap (1-t)) = _ from uniform_difference_tail ht']
  ring

theorem total_le_low {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    volume.real {p : Bid | total p ≤ t} = t^2/2 := by
  rw [← total_lt_low ht]
  apply measureReal_congr
  have h : ∀ᵐ p : Bid ∂volume, total p ≠ t := by
    apply ae_iff.mpr
    simpa using total_level_null t
  filter_upwards [h] with p hp
  exact propext ⟨fun h => lt_of_le_of_ne h hp, fun h => le_of_lt h⟩

theorem total_gt_low {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    volume.real {p : Bid | t < total p} = 1-t^2/2 := by
  have H : {p : Bid | t < total p} = {p : Bid | total p ≤ t}ᶜ := by ext; simp
  rw [H, measureReal_compl (measurableSet_le (by unfold total; fun_prop) measurable_const), total_le_low ht]
  simp

theorem total_gt_high {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) :
    volume.real {p : Bid | t < total p} = (2-t)^2/2 := by
  have h : {p : Bid | t < total p} =
      Prod.map (@id Coordinate) unitInterval.symm ⁻¹' positiveGap (t-1) := by
    ext p
    change t < (p.1:ℝ)+p.2 ↔ t-1 < (p.1:ℝ)-(1-(p.2:ℝ))
    constructor <;> intro h <;> linarith
  have ht' : t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [h, reflectSecond_preserves.measureReal_preimage (measurableSet_positiveGap _).nullMeasurableSet,
    show volume.real (positiveGap (t-1)) = _ from uniform_difference_tail ht']
  ring

private theorem min_total_tail (t : ℝ) :
    volume.real {p : Profile | t < min (total p.1) (total p.2)} =
      (volume.real {y : Bid | t < total y})^2 := by
  have H : {p : Profile | t < min (total p.1) (total p.2)} =
      {y : Bid | t < total y} ×ˢ {y : Bid | t < total y} := by
    ext p
    change t < min (total p.1) (total p.2) ↔ t < total p.1 ∧ t < total p.2
    exact lt_min_iff
  rw [H]
  change ((volume : Measure Bid).prod volume).real _ = _
  rw [measureReal_prod_prod, sq]

private theorem min_total_expectation :
    (∫ p : Profile, min (total p.1) (total p.2)) =
      (∫ t in (0:ℝ)..1, (1-t^2/2)^2) + ∫ t in (1:ℝ)..2, ((2-t)^2/2)^2 := by
  let f := fun p : Profile => min (total p.1) (total p.2)
  let F := fun t : ℝ => volume.real {p : Profile | t < f p}
  have hc : Continuous f := by unfold f total; fun_prop
  have hi : Integrable f volume := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : 0 ≤ᵐ[volume] f := by
    filter_upwards with p
    exact le_min (add_nonneg p.1.1.property.1 p.1.2.property.1)
      (add_nonneg p.2.1.property.1 p.2.2.property.1)
  have ht (t : ℝ) : F t = (volume.real {y : Bid | t < total y})^2 := min_total_tail t
  have hF (t : ℝ) (h : 2 < t) : F t = 0 := by
    have hset : {p : Profile | t < f p} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p H
      have H' : t < total p.1 := (lt_min_iff.mp H).1
      unfold total at H'
      linarith [p.1.1.property.2, p.1.2.property.2]
    simp [F, hset]
  have h01 : (∫ t in Ioc 0 1, F t) = ∫ t in (0:ℝ)..1, (1-t^2/2)^2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t h
    rw [ht, total_gt_low ⟨h.1.le,h.2⟩]
  have h12 : (∫ t in Ioc 1 2, F t) = ∫ t in (1:ℝ)..2, ((2-t)^2/2)^2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t h
    rw [ht, total_gt_high ⟨h.1.le,h.2⟩]
  have hmono : Antitone F := by
    intro u v huv
    exact measureReal_mono (fun x hx => lt_of_le_of_lt huv hx)
  have hI₁ : IntegrableOn F (Ioc 0 1) volume := (hmono.intervalIntegrable (a:=0) (b:=1)).1
  have hI₂ : IntegrableOn F (Ioc 1 2) volume := (hmono.intervalIntegrable (a:=1) (b:=2)).1
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioc 1 2) :=
    Set.disjoint_left.mpr fun x hx hx' => (not_lt_of_ge hx.2) hx'.1
  have hu : Ioc (0:ℝ) 1 ∪ Ioc 1 2 = Ioc 0 2 := Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num)
  change (∫ p : Profile, f p) = _
  rw [hi.integral_eq_integral_meas_lt h0]
  change (∫ t in Ioi 0, F t) = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 2) measurableSet_Ioi
    (fun _ hx => hx.1) (fun t h => hF t (lt_of_not_ge (fun h' => h.2 ⟨h.1,h'⟩))),
    ← hu, setIntegral_union hd measurableSet_Ioc hI₁ hI₂,
    h01, h12]

private theorem min_total_value : (∫ p : Profile, min (total p.1) (total p.2)) = 23/30 := by
  rw [min_total_expectation]
  have hL : (fun x : ℝ => (1-x^2/2)^2) = fun x => (1-x^2) + x^4/4 := by funext x; ring
  have hR : (fun x : ℝ => ((2-x)^2/2)^2) = fun x => (2-x)^4/4 := by funext x; ring
  rw [hL, hR, intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x : ℝ => 1-x^2)).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun x : ℝ => x^4/4)).intervalIntegrable ..),
    intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => x^2)
      (continuous_const.intervalIntegrable ..) ((continuous_id.pow 2).intervalIntegrable ..),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^4) 2]
  norm_num [integral_pow, intervalIntegral.integral_const]

theorem bundle_part_expectation :
    (∫ p : Profile, max ((difference p).1 + (difference p).2) 0) = 7/30 := by
  have H : (fun p : Profile => max ((difference p).1 + (difference p).2) 0) =
      fun p => total p.1 - min (total p.1) (total p.2) := by
    funext p
    unfold difference total
    grind
  rw [H]
  have hi : Integrable (fun p : Profile => total p.1) volume :=
    (show Continuous (fun p : Profile => total p.1) by unfold total; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun p : Profile => min (total p.1) (total p.2)) volume :=
    (show Continuous (fun p : Profile => min (total p.1) (total p.2)) by unfold total; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi hj, min_total_value]
  change (∫ p, total p.1 ∂(volume : Measure Bid).prod volume) - _ = _
  rw [integral_fun_fst, integral_total]
  norm_num

theorem mustSell_candidate_revenue (c : ℝ) : (candidate c none).revenue = 2*c + 637/810 := by
  let a : ℝ := 1/3
  let B := fun p : Profile => max ((difference p).1 + (difference p).2) 0
  have hB : Integrable B volume :=
    (show Continuous B by unfold B difference; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (b) : Integrable (splitGain a b) volume := by
    have H : Continuous (splitGain a b) := by
      cases b <;> change Continuous (fun p => splitGain a _ p) <;>
        simp only [splitGain, difference, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    exact H.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have E (b) : (∫ p : Profile, splitGain a b p) = (1-a)^5/20 := by
    rw [splitGain_expectation (by norm_num [a, mem_Icc])]
    simpa only [sub_add_eq_sub_sub] using RevenueValues.area_item a
  have H : (fun p : Profile => psi (difference p)) =
      fun p => (B p + splitGain a false p) + splitGain a true p := by
    funext p
    exact psi_decomposition (difference p)
  have hsum : Integrable (fun p => B p + splitGain a false p) volume := hB.add (hi false)
  rw [mustSell_revenue_expectation, H, integral_add hsum (hi true), integral_add hB (hi false),
    E, E, integral_splitFee]
  change 2*c + 1 - ((∫ p : Profile, max ((difference p).1 + (difference p).2) 0) + _ + _) + _ = _
  rw [bundle_part_expectation]
  dsimp [a]
  ring

end
end ShiftedAuction
