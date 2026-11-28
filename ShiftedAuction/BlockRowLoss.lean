module
public import ShiftedAuction.TopRowProfile
import Mathlib.Tactic

/-! Upper bound on the profile contribution to the deficit in the corrected block. -/

namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open Set

private def j (y : ℝ) := 32-27*y+7*y^3-y^5
private def k (y : ℝ) := 27-21*y^2+5*y^4
private def dj (y : ℝ) := -27+21*y^2-5*y^4
private def dk (y : ℝ) := -42*y+20*y^3

private theorem j_pos {y : ℝ} (h : y ∈ Icc 0 1) : 0 < j y := by
  have hy2 := mul_self_le_mul_self h.1 h.2
  have hy3 := pow_nonneg h.1 3
  unfold j
  nlinarith only [h.2, mul_nonneg hy3 (show 0 ≤ 7-y^2 by nlinarith only [hy2])]

private theorem k_nonneg {y : ℝ} (h : y ∈ Icc 0 1) : 0 ≤ k y := by
  have hy2 := mul_self_le_mul_self h.1 h.2
  unfold k
  nlinarith only [hy2,sq_nonneg (y^2)]

private theorem derivative_j (y : ℝ) : HasDerivAt j (dj y) y := by
  have h := hasDerivAt_id y
  convert (((h.const_mul 27).const_sub 32).add ((h.pow 3).const_mul 7)).sub (h.pow 5) using 1
  · rfl
  · dsimp [dj]; ring

private theorem derivative_k (y : ℝ) : HasDerivAt k (dk y) y := by
  have h := hasDerivAt_id y
  convert (((h.pow 2).const_mul 21).const_sub 27).add ((h.pow 4).const_mul 5) using 1
  · rfl
  · dsimp [dk]; ring

private theorem ratio_monotone : MonotoneOn (fun z => k z/(j z)^2) (Icc 0 1) := by
  have hD (z : ℝ) (hz : z ∈ Icc 0 1) := (derivative_k z).div ((derivative_j z).pow 2)
    (pow_ne_zero 2 (j_pos hz).ne')
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hD z (interior_subset hz)).differentiableAt.differentiableWithinAt)
  intro z hz
  have h : z ∈ Icc 0 1 := interior_subset hz
  have hi := j_pos h
  let b := 1-z
  have hb : 0 ≤ b := sub_nonneg.mpr h.2
  have ha := h.1
  have hd : dk z*j z-2*k z*dj z =
      1458*b^8+10320*z*b^7+30282*z^2*b^6+47260*z^3*b^5+41798*z^4*b^4+
      20680*z^5*b^3+5280*z^6*b^2+528*z^7*b := by dsimp [b,dk,j,k,dj]; ring
  have hd' : 0 ≤ dk z*j z-2*k z*dj z := hd ▸ (by positivity)
  rw [(hD z h).deriv]
  apply div_nonneg _ (sq_nonneg _)
  change 0 ≤ dk z*(j z)^2-k z*(2*(j z)^1*dj z)
  nlinarith only [mul_nonneg hi.le hd']

private theorem ratio_bound {y : ℝ} (h : y ∈ Icc 0 1) : 5*k y ≤ 6*j y := by
  have H : 0 ≤ 6*j y-5*k y := by
    by_cases hl : y ≤ 1/2
    · let a := 2*y
      let b := 1-a
      have ha : 0 ≤ a := by dsimp [a]; linarith [h.1]
      have hb : 0 ≤ b := by dsimp [b,a]; linarith
      rw [show 6*j y-5*k y =
        (1824*b^5+6528*a*b^4+8712*a^2*b^3+5376*a^3*b^2+1558*a^4*b+184*a^5)/32 by
          dsimp [a,b,j,k]; ring]
      positivity
    · let a := 2*y-1
      let b := 1-a
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hb : 0 ≤ b := by dsimp [b,a]; linarith [h.2]
      rw [show 6*j y-5*k y =
        (184*b^5+282*a*b^4+272*a^2*b^3+872*a^3*b^2+1056*a^4*b+352*a^5)/32 by
          dsimp [a,b,j,k]; ring]
      positivity
  exact sub_nonneg.mp H

private theorem j_chord {y x : ℝ} (hy : y ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    j (y*x) ≤ (1-x)*32+x*j y := by
  have hy' : y^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self hy.1 hy.2]
  have hx' : x^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self hx.1 hx.2]
  have h₂ : 0 ≤ 7-y^2*(1+x^2) := by
    nlinarith only [mul_le_mul hy' (show 1+x^2 ≤ 2 by linarith) (by positivity) (by norm_num)]
  have h := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hy.1 3) hx.1) (sub_nonneg.mpr hx')) h₂
  unfold j
  nlinarith only [h]

theorem block_profile_loss_bound {r s x : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1/3)
    (hx : x ∈ Icc 0 1) :
    bandPrimitive (r*x)*(bandPrimitive s-s*bandProfile s)/(bandPrimitive s)^2
      ≤ (3*r)*(3*x-(9/5)*x^2) := by
  let a := 3*s
  let b := 3*r
  have ha : a ∈ Icc 0 1 := ⟨by dsimp [a]; linarith,by dsimp [a]; linarith⟩
  have hb : b ∈ Icc 0 1 := ⟨by dsimp [b]; linarith,by dsimp [b]; linarith⟩
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hi := j_pos ha
  have hj := j_pos hb
  let R (t : ℝ) := k t/(j t)^2
  have hm : R a ≤ R b := ratio_monotone ha hb hab
  have h₁ : 32*R b ≤ 3 := by
    have he : R b ≤ R 1 := ratio_monotone hb (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hb.2
    rw [show R 1 = 1/11 by norm_num [R,k,j]] at he
    linarith only [he]
  have h₂ : j b*R b ≤ 6/5 := by
    have he : j b*R b = k b/j b := by dsimp [R]; field_simp [hj.ne']
    rw [he]
    apply (div_le_iff₀ hj).mpr
    linarith only [ratio_bound hb]
  have hx' : b*x ∈ Icc 0 1 := ⟨mul_nonneg hb.1 hx.1,by
    nlinarith only [mul_le_mul hb.2 hx.2 hx.1 (by norm_num : (0:ℝ) ≤ 1)]⟩
  have hc := j_chord hb hx
  have hmul := mul_le_mul hc hm (div_nonneg (k_nonneg ha) (sq_nonneg _)) ((j_pos hx').le.trans hc)
  have hblend : j (b*x)*R a ≤ 3-9/5*x := by
    nlinarith only [hmul,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx.2),
      mul_le_mul_of_nonneg_left h₂ hx.1]
  have e₁ : bandPrimitive s = s*j a/128 := by dsimp [a,j,bandPrimitive]; ring
  have e₂ : bandPrimitive s-s*bandProfile s = 3*s^2*k a/128 := by dsimp [a,k,bandPrimitive,bandProfile]; ring
  have e₃ : bandPrimitive (r*x) = r*x*j (b*x)/128 := by dsimp [b,j,bandPrimitive]; ring
  have he : bandPrimitive (r*x)*(bandPrimitive s-s*bandProfile s)/(bandPrimitive s)^2 =
      (3*r)*x*(j (b*x)*R a) := by
    rw [e₂,e₁,e₃]
    dsimp [R]
    field_simp [hs.ne',hi.ne']
    <;> ring
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hblend (mul_nonneg hb.1 hx.1)]

end
end
end ShiftedAuction.Rows
