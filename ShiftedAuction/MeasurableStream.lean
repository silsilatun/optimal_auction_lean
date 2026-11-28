module
public import ShiftedAuction.RegularProfile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open MeasureTheory

theorem tableWeight_measurable : Measurable tableWeight := by
  unfold tableWeight
  repeat' apply Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop)
  exact measurable_const

theorem outerWeight_measurable : Measurable outerWeight := by
  unfold outerWeight
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const) _ tableWeight_measurable
  unfold interfaceWeight
  fun_prop

/-- Joint measurability in the two reports, before differentiating with
respect to the winner's report. -/
theorem measurable_stream {X : Type*} [MeasurableSpace X] {w : ℝ → ℝ}
    (hw : Measurable w) {h l : X → ℝ × ℝ} (hh : Measurable h) (hl : Measurable l) :
    Measurable (fun x => stream w (h x) (l x)) := by
  have hP := (show Differentiable ℝ outerProfile from
    fun v => (hasDerivAt_outerProfile v).differentiableAt).continuous.measurable
  have hI := (show Differentiable ℝ outerPrimitive from
    fun v => (hasDerivAt_outerPrimitive v).differentiableAt).continuous.measurable
  have hS : Measurable (fun t => sumValue (h t)) := by unfold sumValue; fun_prop
  have hρ : Measurable (fun t => rho (l t)) := by unfold rho sumValue; fun_prop
  have ht {P L : X → ℝ} (hp : Measurable P) (hp' : Measurable L) :
      Measurable (fun t => top (sumValue (h t)) (P t) (L t)) := by unfold top tail; fun_prop
  have hu {P L : X → ℝ} (hp : Measurable P) (hp' : Measurable L) :
      Measurable (fun t => strip (sumValue (h t)) (P t) (L t)) := by unfold strip tail; fun_prop
  have ha {P L : X → ℝ} (hp : Measurable P) (hp' : Measurable L) :
      Measurable (fun t => alpha w (sumValue (h t)) (P t) (L t)) := by
    unfold alpha
    apply Measurable.ite (measurableSet_le hS measurable_const) _
      (Measurable.ite (measurableSet_le hS measurable_const) (hu hp hp') (ht hp hp'))
    have hb := hu hp hp'
    unfold radial
    fun_prop
  unfold stream
  apply Measurable.ite (measurableSet_lt hρ measurable_const) _
    ((ha hh.fst hl.fst).sub (ha hh.snd hl.snd))
  have hC : Measurable (fun x => correction (h x) (l x)) := by unfold correction; fun_prop
  exact ((ht hh.fst hl.fst).sub (ht hh.snd hl.snd)).add
    ((show Measurable (fun t => correctionWeight (rho (l t))) by unfold correctionWeight; fun_prop).mul hC)

end
end
end ShiftedAuction.OuterField
