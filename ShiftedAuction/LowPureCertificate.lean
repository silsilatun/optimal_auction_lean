module
public import ShiftedAuction.LowTieDefinitions
public import ShiftedAuction.PackedBox
public import ShiftedAuction.TiePolynomial

/-! The sign of the pure strip numerator over the full low-level
domain. The cube coordinates are `3*s`, `p/s`, and `q/s`. -/
namespace ShiftedAuction
public section
open BoxArithmetic Set

private abbrev pureCube : Expr :=
  let s := Expr.scalar (1/3)*Expr.first
  polyPure s (Expr.second*s) (Expr.third*s)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem pure_cube_nonneg {x y z : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) : 0 ≤ pureCube.real x y z := by
  have hd : pureCube.integerForm.num.grade.bounded ⟨31,7,6⟩ := by decide +kernel
  have hc : pureCube.integerForm.num.packedCheck = true := by decide +kernel
  exact pureCube.nonneg_packed_cube hd hc hx hy hz

theorem pureStripSlack_nonneg {s p q : ℝ} (hs : 0<s) (hs' : s ≤ 1/3)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s) :
    0 ≤ pureStripSlack s p q := by
  have h := pure_cube_nonneg (x:=3*s) (y:=p/s) (z:=q/s)
    ⟨by positivity,by linarith⟩
    ⟨div_nonneg hp hs.le,(div_le_one hs).mpr hp'⟩
    ⟨div_nonneg hq hs.le,(div_le_one hs).mpr hq'⟩
  have level : ((1/3 : ℚ) : ℝ)*(3*s)=s := by push_cast; ring
  simp only [pureCube,evalPure,Expr.real,level,div_mul_cancel₀ _ hs.ne'] at h
  have hi := bandPrimitive_pos_small hs hs'
  rw [← pureNum_eq hi.ne'] at h
  exact (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hi)).mp h

end
end ShiftedAuction
