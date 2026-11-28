module
public import ShiftedAuction.TopRowProfile
public import ShiftedAuction.BlockEdgeGrid
import Mathlib.Tactic

/-! Normalization of the physical top-block right edge by its positive denominator. -/
namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open EdgePolynomial

def blockRight (r s x : ℝ) :=
  -(3/2)*x + bandProfile (-x) - x*bandSlopeMagnitude (r-(s-x))
    - (1/4)*topBracket s x + bandProfile r*topBeta s (s-x)
    + (1-3*r)*(1+r)*x*(33/14-(6/7)*(x/r))

private theorem scaled_P (x : ℝ) : bandProfile x = profileH (3*x) 1/64 := by
  unfold bandProfile profileH; ring
private theorem scaled_I (x : ℝ) : bandPrimitive x = (3*x)*primitiveH (3*x) 1/384 := by
  unfold bandPrimitive primitiveH; ring
private theorem scaled_K (x : ℝ) : bandSlopeMagnitude x = (9/64)*slopeH (3*x) 1 := by
  unfold bandSlopeMagnitude slopeH; ring

theorem normalized_right {r s x : ℝ} (hs : 0 < s) (hS : s ≤ 1/3) (hr : 0 < r) :
    homogeneous (3*x) (3*s) (3*r) 1 =
      (8064*(3*r)*(3*s)*(primitiveH (3*s) 1)^2)*blockRight r s x := by
  have hI := bandPrimitive_pos_small hs hS
  rw [scaled_I] at hI
  have hj : primitiveH (3*s) 1 ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_div] at hI
    exact (lt_irrefl _ hI)
  have hx (u : ℝ) : 3*(s-u) = 3*s-3*u := by ring
  let j := primitiveH (3*s) 1
  let den := (3*s)*j^2
  let br (u : ℝ) := den-(3*u)*primitiveH (3*u) 1*j+2*(3*u)*primitiveH (3*u) 1*profileH (3*s) 1
  have hden : den ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hs.ne') (pow_ne_zero 2 hj)
  have hbr (u : ℝ) : topBracket s u = br u / den := by
    simp only [topBracket,scaled_I,scaled_P,br,den,j]
    field_simp [hs.ne',hj]
    <;> ring
  simp only [homogeneous,blockRight,topBeta,hbr,scaled_I,scaled_P,scaled_K,br,den,j,
    show 3*(-x)=-(3*x) by ring,hx,show 3*(r-(s-x))=3*r-3*s+3*x by ring]
  field_simp [hs.ne',hr.ne',hj]
  <;> ring

end
end
end ShiftedAuction.Rows
