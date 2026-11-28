import MathEconLib.SingleParameter.EnvelopeIC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Ring

/-! Coordinate restrictions of the two-good problem and the edge term in revenue. -/
noncomputable section
open MeasureTheory Set MathEconLib
open scoped Interval

namespace ShiftedAuction

/-- The two allocation probabilities and the payment when only one bid coordinate varies. -/
structure CoordinateMenu (Action : Type*) where
  varied : Action → ℝ
  fixedGood : Action → ℝ
  payment : Action → ℝ
  varied_range : ∀ a, varied a ∈ Icc 0 1
  report : ℝ → Action

namespace CoordinateMenu
variable {Action : Type*} (m : CoordinateMenu Action)

def payoff (c b x : ℝ) (r : Action) : ℝ :=
  (c + x) * m.varied r + (c + b) * m.fixedGood r - m.payment r

def problem (c b : ℝ) : SingleParameterProblem Action where
  lowestType := 0
  highestType := 1
  allocation := m.varied
  allocation_range := m.varied_range
  payment r := m.payment r - c * m.varied r - (c + b) * m.fixedGood r
  strategy := m.report

theorem payoff_eq (c b x : ℝ) (r : Action) :
    (m.problem c b).payoff x r = m.payoff c b x r := by
  unfold SingleParameterProblem.payoff problem payoff
  ring

def Truthful (c b : ℝ) : Prop :=
  ∀ x ∈ Icc 0 1, ∀ r ∈ Icc 0 1,
    m.payoff c b x (m.report r) ≤ m.payoff c b x (m.report x)

theorem typeDeviationIC {c b : ℝ} (h : m.Truthful c b) :
    SingleParameterProblem.HasTypeDeviationIC (m.problem c b) := by
  constructor
  intro x hx r hr
  change (m.problem c b).payoff x (m.report r) ≤ (m.problem c b).payoff x (m.report x)
  simpa only [m.payoff_eq] using h x hx r hr

theorem utility_eq (c b x : ℝ) : (m.problem c b).U x = m.payoff c b x (m.report x) :=
  m.payoff_eq c b x (m.report x)

theorem envelope {c b : ℝ} (h : m.Truthful c b) (x : ℝ) (hx : x ∈ Icc 0 1) :
    m.payoff c b x (m.report x) = m.payoff c b 0 (m.report 0) +
      ∫ t in (0 : ℝ)..x, m.varied (m.report t) := by
  letI := m.typeDeviationIC h
  have H := (m.problem c b).integral_rep x hx
  change (m.problem c b).U x = (m.problem c b).U 0 + ∫ t in (0:ℝ)..x, m.varied (m.report t) at H
  simpa only [m.utility_eq] using H

/-- Integration by parts gives one boundary value per varied good. -/
theorem weighted_allocation {c b : ℝ} (h : m.Truthful c b) :
    (∫ x in (0 : ℝ)..1, x * m.varied (m.report x)) =
      m.payoff c b 1 (m.report 1) - ∫ x in (0 : ℝ)..1, m.payoff c b x (m.report x) := by
  let P := m.problem c b
  letI : SingleParameterProblem.HasTypeDeviationIC P := m.typeDeviationIC h
  have hU : AbsolutelyContinuousOnInterval P.U 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
    rw [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    exact P.lipschitz
  have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hd : ∀ᵐ x : ℝ, x ∈ Icc 0 1 → HasDerivAt P.U (P.q x) x :=
    (ae_restrict_iff' measurableSet_Icc).mp P.aeDifferentiable
  have heq : (∫ x in (0 : ℝ)..1, x * P.q x) = ∫ x in (0 : ℝ)..1, x * deriv P.U x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hdx hx
    have hx' : x ∈ Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using (uIoc_subset_uIcc hx)
    rw [(hdx hx').deriv]
  calc
    _ = ∫ x in (0 : ℝ)..1, x * deriv P.U x := heq
    _ = P.U 1 - ∫ x in (0 : ℝ)..1, P.U x := by
      simpa using hid.integral_mul_deriv_eq_deriv_mul hU
    _ = _ := by simp only [P, m.utility_eq]

end CoordinateMenu
end ShiftedAuction
