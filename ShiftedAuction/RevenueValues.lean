import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The one-dimensional integrals in the revenue calculation of §2. -/
noncomputable section
open MeasureTheory
namespace ShiftedAuction.RevenueValues

private theorem reflected_power (b : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..b, (b-x)^n) = b^(n+1)/(n+1) := by
  calc
    _ = ∫ x in b-b..b-0, x^n := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) b
    _ = _ := by simp [integral_pow]

theorem area_item (a : ℝ) :
    (∫ t in (0:ℝ)..1-a, (1-a-t)^4/4) = (1-a)^5/20 := by
  rw [intervalIntegral.integral_div, reflected_power]
  norm_num
  <;> ring

theorem edge_item (a : ℝ) :
    (∫ t in (0:ℝ)..1-a, (1-a-t)^3/2) = (1-a)^4/8 := by
  rw [intervalIntegral.integral_div, reflected_power]
  norm_num
  <;> ring

theorem edge_bundle :
    (∫ t in (0:ℝ)..1, t + (1-t)^3/6) = 13/24 := by
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t:ℝ => t)).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun t:ℝ => (1-t)^3/6)).intervalIntegrable ..),
    intervalIntegral.integral_div, reflected_power, integral_id]
  norm_num

theorem area_bundle :
    (∫ t in (-1:ℝ)..0, (1+t)^4/6) +
    (∫ t in (0:ℝ)..1, (t+(1-t)^3/6)*(1-t)) = 7/30 := by
  have posInt : (∫ t in (0:ℝ)..1, (t+(1-t)^3/6)*(1-t)) =
      ∫ t in (0:ℝ)..1, (t-t^2)+(1-t)^4/6 := by
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have negInt : (∫ t in (-1:ℝ)..0, (1+t)^4/6) = 1/30 := by
    rw [intervalIntegral.integral_div]
    have H := intervalIntegral.integral_comp_add_left (a:=(-1:ℝ)) (b:=0) (fun x:ℝ => x^4) 1
    rw [H, integral_pow]
    norm_num
  rw [negInt, posInt, intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t:ℝ => t-t^2)).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun t:ℝ => (1-t)^4/6)).intervalIntegrable ..),
    intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t : ℝ => t)).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun t:ℝ => t^2)).intervalIntegrable ..),
    integral_id, integral_pow, intervalIntegral.integral_div, reflected_power]
  norm_num

def splitPremium (a : ℝ) := 23/30 + (1-a)^4*(6*a-1)/10

theorem assemble_split (a : ℝ) :
    2*(-3*(7/30+(1-a)^5/10) + 2*(13/24+(1-a)^4/8)) = splitPremium a := by
  unfold splitPremium
  ring

theorem premium_at_third : splitPremium (1/3) = 637/810 := by norm_num [splitPremium]

theorem premium_max {a : ℝ} (hb : a ≤ 1) :
    splitPremium a ≤ splitPremium (1/3) := by
  have factor : splitPremium (1/3) - splitPremium a =
      (a-1/3)^2 * (2/45 + 2/15*(1-a) + 3/10*(1-a)^2 + 3/5*(1-a)^3) := by
    unfold splitPremium
    ring
  rw [← sub_nonneg, factor]
  have : 0 ≤ 1-a := sub_nonneg.mpr hb
  positivity

/-- The mass transferred by the reserve, paid for with the lost sale probability. -/
theorem reserve_gain {e c : ℝ} (h : 3*e^2 + 4*c*e = 2) :
    e^3/3 - 3*e^5/10 - 2*c*(e^2/2)^2 = e^3/12 + 3*e^5/40 := by
  linear_combination -(e^3/8)*h

end ShiftedAuction.RevenueValues
