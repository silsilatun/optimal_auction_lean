module
public import ShiftedAuction.LowDensity
import Mathlib.Tactic

/-! Entry into the top block. The elementary one-variable inequalities
are evaluated in the Bernstein basis of the profile band. -/

namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open Set

def topBracket (s u : ℝ) : ℝ :=
  1 - bandPrimitive u / bandPrimitive s +
    s * bandPrimitive u * bandProfile s / (bandPrimitive s)^2

def topBeta (s u : ℝ) : ℝ := topBracket s u - s * bandProfile u / bandPrimitive s

theorem band_signs {v : ℝ} (hv : -(1/3:ℝ) ≤ v) (hw : v ≤ 1/3) :
    0 ≤ bandProfile v ∧ 0 ≤ 1/2-3/2*v-bandProfile v ∧ 0 ≤ bandSlopeMagnitude v := by
  let a := (1+3*v)/2
  let b := (1-3*v)/2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hp : bandProfile v = (32*b^5+160*a*b^4+272*a^2*b^3+48*a^3*b^2)/64 := by
    dsimp [bandProfile, a, b]; ring
  have hψ : 1/2-3/2*v-bandProfile v =
      (32*b^5+96*a*b^4+112*a^2*b^3+208*a^3*b^2+64*a^4*b)/64 := by
    dsimp [bandProfile, a, b]; ring
  have hk : bandSlopeMagnitude v = (144*a*b^3+1008*a^2*b^2+144*a^3*b)/64 := by
    dsimp [bandSlopeMagnitude, a, b]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]; positivity
  · rw [hψ]; positivity
  · rw [hk]; positivity

/-- One-variable estimates underlying the top bracket.  The same constant 9/2
bounds −P'/P from below and (I−sP)/(sI) from above. -/
private theorem band_ratio_bounds {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ 1/3) :
    0 ≤ bandPrimitive x - x * bandProfile x ∧
    bandPrimitive x - x * bandProfile x ≤ (9/2)*x*bandPrimitive x ∧
    (9/2)*bandProfile x ≤ bandSlopeMagnitude x := by
  let a := 3*x
  let b := 1-a
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b,a]; linarith
  have hD : bandPrimitive x-x*bandProfile x =
      x * (27*a*b^4+108*a^2*b^3+141*a^3*b^2+66*a^4*b+11*a^5)/128 := by
    dsimp [bandPrimitive, bandProfile, a, b]; ring
  have hJ : (9/2)*x*bandPrimitive x-(bandPrimitive x-x*bandProfile x) =
      x * (42*a*b^5+129*a^2*b^4+138*a^3*b^3+81*a^4*b^2+44*a^5*b+11*a^6)/256 := by
    dsimp [bandPrimitive, bandProfile, a, b]; ring
  have hk : bandSlopeMagnitude x-(9/2)*bandProfile x =
      (18*b^5+333*a*b^4+900*a^2*b^3+756*a^3*b^2+144*a^4*b)/128 := by
    dsimp [bandProfile, bandSlopeMagnitude, a, b]; ring
  refine ⟨?_, sub_nonneg.mp ?_, sub_nonneg.mp ?_⟩
  · rw [hD]; positivity
  · rw [hJ]; positivity
  · rw [hk]; positivity

theorem topBracket_beta_bounds {s u : ℝ} (hs : 0 < s) (hS : s ≤ 1/3)
    (hu : 0 ≤ u) (hus : u ≤ s) :
    0 ≤ topBracket s u ∧ topBracket s u ≤ 1 ∧ topBeta s u ≤ 0 := by
  let I := bandPrimitive s
  let D := I-s*bandProfile s
  have hi : 0 < I := bandPrimitive_pos_small hs hS
  have hP (x : ℝ) (hx : x ∈ Icc 0 s) : 0 ≤ bandProfile x :=
    (band_signs (by linarith [hx.1]) (hx.2.trans hS)).1
  have hIm : MonotoneOn bandPrimitive (Icc 0 s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (hasDerivAt_bandPrimitive x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_bandPrimitive x).hasDerivWithinAt)
      (fun x hx => hP x (interior_subset hx))
  have huI : 0 ≤ bandPrimitive u := by
    simpa [show bandPrimitive 0 = 0 by norm_num [bandPrimitive]] using
      hIm (left_mem_Icc.mpr hs.le) ⟨hu,hus⟩ hu
  have huIs : bandPrimitive u ≤ I := hIm ⟨hu,hus⟩ (right_mem_Icc.mpr hs.le) hus
  have hD := band_ratio_bounds hs.le hS
  have hD₀ : 0 ≤ D := hD.1
  have hDI : D ≤ I := sub_le_self _ (mul_nonneg hs.le (hP s (right_mem_Icc.mpr hs.le)))
  have hprod := mul_le_mul huIs hDI hD₀ hi.le
  have hden : bandPrimitive s ≠ 0 := hi.ne'
  have hn : topBracket s u * I^2 = I^2 - bandPrimitive u * D := by
    dsimp only [topBracket, I, D]
    field_simp [hden]
    <;> ring
  have hlow : 0 ≤ topBracket s u := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hi)).mp (by
    rw [hn]
    nlinarith only [hprod])
  have hhigh : topBracket s u ≤ 1 := (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hi)).mp (by
    rw [hn, one_mul]
    linarith [mul_nonneg huI hD₀])
  /- The numerator of β is monotone, and vanishes at its right endpoint. -/
  let N (x : ℝ) := I^2 - bandPrimitive x * D - bandProfile x * (s*I)
  have hN (x : ℝ) : HasDerivAt N
      (-(bandProfile x*D) - (-bandSlopeMagnitude x)*(s*I)) x := by
    convert (((hasDerivAt_bandPrimitive x).mul_const D).const_sub (I^2)).sub
      ((hasDerivAt_bandProfile x).mul_const (s*I)) using 1 <;> ring
  have hm : MonotoneOn N (Icc 0 s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (hN x).continuousAt.continuousWithinAt)
      (fun x _ => (hN x).hasDerivWithinAt)
    intro x hx
    have hx' : x ∈ Icc 0 s := interior_subset hx
    have lower := (band_ratio_bounds hx'.1 (hx'.2.trans hS)).2.2
    have upper : D ≤ (9/2)*s*I := hD.2.1
    have h₁ := mul_le_mul_of_nonneg_left upper (hP x hx')
    have h₂ := mul_le_mul_of_nonneg_right lower (mul_nonneg hs.le hi.le)
    nlinarith only [h₁, h₂]
  have hNs : N s = 0 := by dsimp [N,D,I]; ring
  have hNu := hm ⟨hu,hus⟩ (right_mem_Icc.mpr hs.le) hus
  rw [hNs] at hNu
  refine ⟨hlow, hhigh, (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hi)).mp ?_⟩
  rw [zero_mul]
  have heq : topBeta s u * I^2 = N u := by
    unfold topBeta
    rw [sub_mul, hn]
    dsimp only [N,I,D]
    field_simp [hden]
    <;> ring
  rwa [heq]

/-- Positivity of the actual partial row sum on the entry v₁+v₂=1/3.
The complementary winner coordinates add to σ and eⱼ=vⱼ−uⱼ. -/
theorem top_entry_profile {s u₁ u₂ v₁ v₂ : ℝ} (hs : 0 < s) (hS : s ≤ 1/3)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu : u₁+u₂=s)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv : v₁+v₂=1/3) :
    0 ≤ (1/2-3/2*(v₁-u₁)-bandProfile (v₁-u₁)) +
      u₁*bandSlopeMagnitude (v₂-u₂) + bandProfile v₁*topBracket s u₁ -
      bandProfile v₂ * topBeta s u₂ := by
  have hψ := (band_signs (v := v₁-u₁) (by linarith) (by linarith)).2.1
  have hk := (band_signs (v := v₂-u₂) (by linarith) (by linarith)).2.2
  have hp₁ := (band_signs (v := v₁) (by linarith) (by linarith)).1
  have hp₂ := (band_signs (v := v₂) (by linarith) (by linarith)).1
  have Hb := (topBracket_beta_bounds hs hS hu₁ (by linarith)).1
  have Hβ := (topBracket_beta_bounds hs hS hu₂ (by linarith)).2.2
  linarith [mul_nonneg hu₁ hk, mul_nonneg hp₁ Hb, mul_nonpos_of_nonneg_of_nonpos hp₂ Hβ]

end
end
end ShiftedAuction.Rows
