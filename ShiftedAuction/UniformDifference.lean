import ShiftedAuction.Model
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tail area of the difference of two independent uniform coordinates. -/

open MeasureTheory Set
namespace ShiftedAuction
noncomputable section

theorem uniform_positive_excess {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x : Coordinate, max ((x:ℝ)-t) 0) = (1-t)^2/2 := by
  have hf : Continuous (fun x : ℝ => max (x-t) 0) := by fun_prop
  rw [integral_subtype measurableSet_Icc (fun x : ℝ => max (x-t) 0), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 t)
    (hf.intervalIntegrable t 1)]
  have L : (∫ x in (0:ℝ)..t, max (x-t) 0) = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    exact max_eq_right (sub_nonpos.mpr hx.2)
  have R : (∫ x in t..1, max (x-t) 0) = ∫ x in t..1, x-t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.2] at hx
    exact max_eq_left (sub_nonneg.mpr hx.1)
  rw [L, R, intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ => t)
    (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const]
  simp
  ring

/-- The strict inequality leaves the diagonal tie out of the event. -/
theorem uniform_difference_tail {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    volume.real {p : Bid | t < (p.1:ℝ) - p.2} = (1-t)^2/2 := by
  let A : Set Bid := {p | t < (p.1:ℝ) - p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hint : Integrable (A.indicator (1 : Bid → ℝ)) volume :=
    (integrable_const 1).indicator hA
  change volume.real A = _
  rw [← integral_indicator_one hA]
  change (∫ p, A.indicator 1 p ∂(volume : Measure Coordinate).prod volume) = _
  rw [integral_prod _ hint, ← uniform_positive_excess ht]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∫ y : Coordinate, A.indicator (1 : Bid → ℝ) (x,y)) = max ((x:ℝ)-t) 0
  by_cases hx : 0 ≤ (x:ℝ)-t
  · let k : Coordinate := ⟨(x:ℝ)-t, hx, by linarith [x.property.2, ht.1]⟩
    have hsec : (fun y : Coordinate => A.indicator (1 : Bid → ℝ) (x,y)) =
        (Iio k).indicator (1 : Coordinate → ℝ) := by
      funext y
      have h : (x,y) ∈ A ↔ y ∈ Iio k := by
        change t < (x:ℝ) - y ↔ (y:ℝ) < x-t
        constructor <;> intro h <;> linarith
      simp only [Set.indicator, h, Pi.one_apply]
    rw [hsec, integral_indicator_one measurableSet_Iio, measureReal_def, unitInterval.volume_Iio,
      ENNReal.toReal_ofReal k.property.1, max_eq_left hx]
  · have hsec : (fun y : Coordinate => A.indicator 1 (x,y)) = fun _ => (0:ℝ) := by
      funext y
      apply Set.indicator_of_notMem
      change ¬t < (x:ℝ) - y
      linarith [y.property.1]
    rw [hsec, max_eq_right (le_of_not_ge hx)]
    simp

def regroup (p : Profile) : Bid × Bid := ((p.1.1,p.2.1),(p.1.2,p.2.2))

/-- Regroup the four coordinates by good instead of by bidder. -/
theorem measurePreserving_regroup : MeasurePreserving regroup volume volume := by
  let μ : Measure Coordinate := volume
  have a₃ := measurePreserving_prodAssoc μ μ μ
  have a₄ := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have hs : MeasurePreserving (@Prod.swap Coordinate Coordinate) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have mid := a₃.comp ((hs.prod (MeasurePreserving.id μ)).comp (a₃.symm _))
  exact (a₄.symm _).comp (((MeasurePreserving.id μ).prod mid).comp a₄)

def positiveGap (t : ℝ) : Set Bid := {p | t < (p.1:ℝ) - p.2}
def negativeGap (t : ℝ) : Set Bid := Prod.swap ⁻¹' positiveGap t

theorem measurableSet_positiveGap (t : ℝ) : MeasurableSet (positiveGap t) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem measurableSet_negativeGap (t : ℝ) : MeasurableSet (negativeGap t) :=
  measurable_swap (measurableSet_positiveGap t)

/-- Area of the two-dimensional rectangle of opposite coordinate differences. -/
theorem opposite_gaps_mass {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    volume.real (regroup ⁻¹' (positiveGap t ×ˢ negativeGap t)) = (1-t)^4/4 ∧
    volume.real (regroup ⁻¹' (negativeGap t ×ˢ positiveGap t)) = (1-t)^4/4 := by
  have hpos := measurableSet_positiveGap t
  have hneg := measurableSet_negativeGap t
  have hp : volume.real (positiveGap t) = (1-t)^2/2 := uniform_difference_tail ht
  have hn : volume.real (negativeGap t) = (1-t)^2/2 :=
    (Measure.measurePreserving_swap.measureReal_preimage hpos.nullMeasurableSet).trans hp
  constructor
  · rw [measurePreserving_regroup.measureReal_preimage (hpos.prod hneg).nullMeasurableSet]
    change ((volume : Measure Bid).prod volume).real _ = _
    rw [measureReal_prod_prod, hp, hn]
    ring
  · rw [measurePreserving_regroup.measureReal_preimage (hneg.prod hpos).nullMeasurableSet]
    change ((volume : Measure Bid).prod volume).real _ = _
    rw [measureReal_prod_prod, hp, hn]
    ring

end
end ShiftedAuction
