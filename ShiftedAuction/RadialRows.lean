module
public import ShiftedAuction.OuterField
public import ShiftedAuction.CornerIntegration
import Mathlib.Tactic

/-! The radial winner region of the must-sell construction, including its
physical signed losing measure. Here the row and column densities are both 3/2. -/

namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open MeasureTheory Set Boundary OuterField
open scoped Topology

def radialCoefficient (s : ℝ) := 3/2 - 1/s^2

private def radialStream (x y : ℝ) := (1-(x+y))*(y-x)/(2*(x+y))

private theorem stream_on_radial {x y : ℝ} {l : ℝ × ℝ}
    (hs : x+y ≤ 1/8) (hl : 1/3 ≤ rho l) :
    stream tableWeight (x,y) l = radialStream x y := by
  unfold stream
  rw [if_neg (not_lt.mpr hl)]
  change alpha tableWeight (x+y) x l.1 - alpha tableWeight (x+y) y l.2 = _
  have hw : tableWeight (x+y) = 0 := by rw [tableWeight,if_pos hs]
  simp only [alpha, if_pos (show x+y ≤ 1/5 by linarith), hw,
    sub_zero, one_mul, zero_mul, add_zero, radial, radialStream]
  ring

/-- On the open radial winner region the actual derivatives in the definition
of the field reduce to scalar multiplication by 3/2−1/s². -/
theorem field_on_radial {x y : ℝ} {l : ℝ × ℝ}
    (hs : 0 < x+y) (hsmall : x+y < 1/8) (hl : 1/3 ≤ rho l) :
    field tableWeight (x,y) l = (x*radialCoefficient (x+y), y*radialCoefficient (x+y)) := by
  have h₁ := (hasDerivAt_id y).const_add x
  have h₂ := (hasDerivAt_id x).add_const y
  have hd₁ : HasDerivAt (radialStream x) (-1/2 + x/(x+y)^2) y := by
    convert (((h₁.const_sub 1).mul ((hasDerivAt_id y).sub_const x)).div
        (h₁.const_mul 2) (mul_ne_zero (by norm_num) hs.ne')) using 1
    · rfl
    · simp only [id_eq,Pi.mul_apply]
      field_simp [hs.ne']
      <;> ring
  have hd₂ : HasDerivAt (fun t => radialStream t y) (1/2 - y/(x+y)^2) x := by
    convert (((h₂.const_sub 1).mul ((hasDerivAt_id x).const_sub y)).div
        (h₂.const_mul 2) (mul_ne_zero (by norm_num) hs.ne')) using 1
    · rfl
    · simp only [id_eq,Pi.mul_apply]
      field_simp [hs.ne']
      <;> ring
  have hy : (fun t => stream tableWeight (x,t) l) =ᶠ[𝓝 y] radialStream x := by
    filter_upwards [gt_mem_nhds (show y < 1/8-x by linarith)] with t ht
    exact stream_on_radial (by linarith) hl
  have hx : (fun t => stream tableWeight (t,y) l) =ᶠ[𝓝 x] (fun t => radialStream t y) := by
    filter_upwards [gt_mem_nhds (show x < 1/8-y by linarith)] with t ht
    exact stream_on_radial (by linarith) hl
  change (3*x/2-1/2-_, 3*y/2-1/2+_) = _
  rw [(hd₁.congr_of_eventuallyEq hy).deriv, (hd₂.congr_of_eventuallyEq hx).deriv]
  unfold radialCoefficient
  congr 1 <;> ring

/-- The action consists of the unit atom, the two axis traces, and the density
−3 on the actual loser triangle. The diagonal has zero jump. -/
def radialLoser (x y : ℝ) (φ : ℝ × ℝ → ℝ) :=
  let s := x+y
  let a := x*radialCoefficient s
  let b := y*radialCoefficient s
  φ (0,0) + (∫ t in (0:ℝ)..s, a*φ (0,t)+b*φ (t,0)) +
    ∫ q in levelCell 0 s (fun _ => 0) id, (-3:ℝ)*φ q

private theorem radial_no_jump {x y : ℝ} (hs : 0 < x+y) :
    2*Boundary.center (x+y) (x+y) - x*radialCoefficient (x+y) - y*radialCoefficient (x+y) = 0 := by
  unfold Boundary.center radialCoefficient
  field_simp [hs.ne']
  <;> ring

private theorem radialLoser_eq_physical {x y : ℝ} (hs : 0 < x+y) (φ : ℝ × ℝ → ℝ) :
    radialLoser x y φ = physicalLoserAction (x+y) (x+y)
      (x*radialCoefficient (x+y)) (y*radialCoefficient (x+y)) φ := by
  have hempty : levelCell (x+y) (x+y) (fun _ => 0) id = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    exact (not_lt_of_ge h.1.2) h.1.1
  simp [radialLoser, physicalLoserAction, radial_no_jump hs, hempty]

theorem radialLoser_mass {x y : ℝ} (hs : 0 < x+y) : radialLoser x y (fun _ => 1) = 0 := by
  rw [radialLoser_eq_physical hs, physicalLoserAction_eq hs le_rfl _ _ continuous_const]
  exact cornerLoserAction_one hs le_rfl _ _

theorem radialLoser_nonpos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x+y) (hsmall : x+y ≤ 1/3) {φ : ℝ × ℝ → ℝ}
    (hc : Continuous φ) (hconv : ConvexOn ℝ univ φ) (hm : Monotone φ) :
    radialLoser x y φ ≤ 0 := by
  have hk : radialCoefficient (x+y) ≤ 0 := by
    apply sub_nonpos.mpr
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hsmall), hsmall]
  rw [radialLoser_eq_physical hs]
  exact physicalLoserAction_nonpos hs le_rfl hsmall (mul_nonpos_of_nonneg_of_nonpos hx hk)
    (mul_nonpos_of_nonneg_of_nonpos hy hk) (radial_no_jump hs).le hc hconv hm

end
end
end ShiftedAuction.Rows
