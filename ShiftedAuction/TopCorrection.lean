module
public import ShiftedAuction.OuterField
import Mathlib.Tactic

/-! Compact correction on the small upper triangle of loser types. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set

def topQ (b : ℝ) := 6*(b-1/2)^2-1/2
def topY (u v b : ℝ) := b-1/2+(1-b)*u-2*b*v
def correctionG (u v b : ℝ) := (3/7)*u*(-9*(b-1/2)-2*topQ b*topY u v b)

theorem correction_tie_upper {u b : ℝ} (hu : u ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    correctionG u (1-u) b ≤ 3/2-b := by
  have h₀ := hb.1
  have h₁ : 0 ≤ 1-b := sub_nonneg.mpr hb.2
  have h₂ := hu.1
  have h₃ : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have h₄ : 0 ≤ 21/2-7*b := by linarith [hb.2]
  have he : 7*(3/2-b-correctionG u (1-u) b) =
      (2*b+18*b^2)*u^2 + 2*(9/4+7*b/2+9*b*(1-b)+18*b^2*(1-b))*(1-u)*u
      +(21/2-7*b)*(1-u)^2 := by unfold correctionG topQ topY; ring
  have hn : 0 ≤ 7*(3/2-b-correctionG u (1-u) b) := he ▸ (by positivity)
  linarith

private theorem correction_axis_upper {u b : ℝ} (hu : u ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    correctionG u 0 b ≤ 2 := by
  have h₀ := hb.1
  have h₁ : 0 ≤ 1-b := sub_nonneg.mpr hb.2
  have h₂ := hu.1
  have h₃ : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have h₄ : 0 ≤ 23/4-3*b/2 := by linarith [hb.2]
  have he : 7*(2-correctionG u 0 b) =
      (7/2+9*b+18*b^2)*u^2 + 2*(23/4-3*b/2+27*b*(1-b)+18*b^3)*u*(1-u)
      +14*(1-u)^2 := by unfold correctionG topQ topY; ring
  have hn : 0 ≤ 7*(2-correctionG u 0 b) := he ▸ (by positivity)
  linarith

/-- Uniform bounds for each component of the scaled correction (Lemma D5). -/
theorem correctionG_bounds {u v b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u+v ≤ 1) (hb : b ∈ Icc 0 1) : correctionG u v b ∈ Icc (-18/7) 2 := by
  have hu' : u ≤ 1 := by linarith
  have hr : 0 ≤ 1-u-v := by linarith
  have hqlo : -1/2 ≤ topQ b := by unfold topQ; nlinarith [sq_nonneg (b-1/2)]
  have hqhi : topQ b ≤ 1 := by unfold topQ; nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]
  have hy₁ : -(3/2) ≤ topY u v b := by
    unfold topY
    nlinarith only [mul_nonneg hr (show 0 ≤ b+1 by linarith [hb.1]),
      mul_nonneg hv (sub_nonneg.mpr hb.2),hu]
  have hy₂ : topY u v b ≤ 1/2 := by
    unfold topY
    nlinarith only [mul_nonneg hr (sub_nonneg.mpr hb.2),
      mul_nonneg hv (show 0 ≤ b+1 by linarith [hb.1])]
  have hprod : topQ b * topY u v b ≤ 3/4 := by
    rcases le_total 0 (topQ b) with hp | hn
    · nlinarith only [mul_le_mul_of_nonneg_left hy₂ hp,hqhi]
    · nlinarith only [mul_le_mul_of_nonpos_left hy₁ hn,hqlo]
  constructor
  · have hfactor : -6 ≤ -9*(b-1/2)-2*topQ b*topY u v b := by linarith [hb.2]
    unfold correctionG
    nlinarith only [mul_le_mul_of_nonneg_left hfactor hu,hu']
  · let k := (12/7)*topQ b*b*u
    have ha (a : ℝ) : correctionG u a b = correctionG u 0 b + k*a := by
      dsimp [correctionG,topY,k]; ring
    have h₀ := correction_axis_upper ⟨hu,hu'⟩ hb
    have h₁ := correction_tie_upper ⟨hu,hu'⟩ hb
    rw [ha (1-u)] at h₁
    rw [ha v]
    rcases le_total 0 k with hk | hk
    · linarith [mul_le_mul_of_nonneg_left (show v ≤ 1-u by linarith) hk,hb.1]
    · linarith [mul_nonpos_of_nonpos_of_nonneg hk hv]

/-- The correction in the stream is differentiated in the original winner coordinate.
The factor r from the change of variables is part of the conclusion. -/
theorem correction_first_derivative (x y : ℝ) (l : ℝ × ℝ) (hr : rho l ≠ 0) :
    HasDerivAt (fun t => correction (x,t) l)
      (-(rho l)*correctionG ((1-x)/rho l) ((1-y)/rho l) ((1-l.1)/rho l)) y := by
  let r := rho l
  let u := (1-x)/r
  let b := (1-l.1)/r
  let v := fun t : ℝ => (1-t)/r
  have hv : HasDerivAt v (-1/r) y := by
    simpa [v] using ((hasDerivAt_id y).const_sub 1).div_const r
  let a := b-1/2+(1-b)*u
  have hk := (hv.const_mul b).const_sub a
  have hW := (hk.const_mul (2*topQ b)).const_sub (-9*(b-1/2))
  have H := (hv.const_mul (3/7*r^2*u)).mul hW
  convert H using 1
  · rfl
  · dsimp [v,r,u,b,a,correctionG,topY]
    field_simp [hr]
    <;> ring

end
end
end ShiftedAuction.OuterField
