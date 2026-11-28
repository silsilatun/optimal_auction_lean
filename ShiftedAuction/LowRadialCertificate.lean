module
public import ShiftedAuction.LowTieDefinitions
import ShiftedAuction.TiePolynomial
import ShiftedAuction.PackedBox
import Mathlib.Tactic

/-! The radial contribution to the tie slack on the reserve transition.
The three unit coordinates are the relative level and the two fractions
of that level. Clearing the positive denominator gives a polynomial. -/
namespace ShiftedAuction
public section
noncomputable section
open BoxArithmetic Set

private def radialPolynomial : Expr :=
  let s := Expr.scalar (1/8) + Expr.scalar (1/80)*Expr.first
  let p := Expr.second*s
  let q := Expr.third*s
  Expr.scalar 13*s^2*polyI s*polyRadial s p q - (Expr.scalar 2-s)*polyCorrection s p q

private theorem eval_radialPolynomial (x y z : ℝ) :
    radialPolynomial.real x y z =
      let s := 1/8+(1/80)*x
      13*s^2*bandPrimitive s*radialNum s (y*s) (z*s) - (2-s)*correctionNum s (y*s) (z*s) := by
  simp only [radialPolynomial,real_sub,real_mul,real_pow,real_add,evalI,evalRadial,evalCorr,real_scalar,
    Expr.real]
  norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem radialPolynomial_nonneg {x y z : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) : 0 ≤ radialPolynomial.real x y z := by
  have hd : radialPolynomial.integerForm.num.grade.bounded ⟨31,7,6⟩ := by decide +kernel
  have hc : radialPolynomial.integerForm.num.packedCheck = true := by decide +kernel
  exact radialPolynomial.nonneg_packed_cube hd hc hx hy hz

theorem interfaceRadialSlack_nonneg {s p q : ℝ} (hlo : 1/8 ≤ s) (hhi : s ≤ 11/80)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s) :
    0 ≤ radialSlack s p q - (2-s)*tieCorrection s p q / (13*s^3) := by
  have hs : 0 < s := by linarith
  have hi := bandPrimitive_pos_small hs (show s ≤ 1/3 by linarith)
  have hx : 80*(s-1/8) ∈ Icc 0 1 := ⟨by linarith,by linarith⟩
  have h := radialPolynomial_nonneg hx
    (⟨div_nonneg hp hs.le,(div_le_one hs).mpr hp'⟩ : p/s ∈ Icc 0 1)
    (⟨div_nonneg hq hs.le,(div_le_one hs).mpr hq'⟩ : q/s ∈ Icc 0 1)
  rw [eval_radialPolynomial] at h
  dsimp only at h
  rw [show 1/8+(1/80)*(80*(s-1/8)) = s by ring,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne'] at h
  rw [← radialNum_eq hs.ne',← correctionNum_eq hs.ne' hi.ne'] at h
  apply (mul_nonneg_iff_of_pos_right (show 0 < 13*s^4*bandPrimitive s by positivity)).mp
  field_simp [hs.ne']
  nlinarith only [h]

end
end
end ShiftedAuction
