module
public import ShiftedAuction.BlockRowField
public import ShiftedAuction.TopRows
import ShiftedAuction.OuterBounds
import Mathlib.Tactic

/-! Uniform upper bound for the actual density in the corrected top block. -/
namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open Set OuterField

private theorem block_slope_upper {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < u+v) (hsr : u+v ≤ a+b) (hr : a+b ≤ 1/3) :
    blockRowSlope u v a b ≤ 81/64+51/7 := by
  let r := a+b
  let s := u+v
  let U := u/r
  let V := v/r
  let B := a/r
  have hr' : 0 < r := hs.trans_le hsr
  have hu' : 0 ≤ U := div_nonneg hu hr'.le
  have hv' : 0 ≤ V := div_nonneg hv hr'.le
  have hUV : U+V ≤ 1 := by dsimp [U,V]; rw [← add_div]; exact (div_le_one hr').mpr hsr
  have hB : B ∈ Icc 0 1 := ⟨div_nonneg ha hr'.le,(div_le_one hr').mpr (by dsimp [r];linarith)⟩
  have hG := (correctionG_bounds hu' hv' hUV hB).1
  have hL : -9 ≤ correctionL U V B := (OuterBounds.top_block_bounds hB hu' hv' hUV).1
  have hS := outer_on_band (v:=s) (by dsimp [s]; linarith) (hsr.trans hr)
  have hU := outer_on_band (v:=u) (by linarith) (by linarith)
  have hBr : topTailDerivative s u = topBracket s u := by
    simp only [topTailDerivative,tail,topBracket,hU.2.1,hS.2.1,hS.1]
  have hβ := topBracket_beta_bounds hs (hsr.trans hr) hu (show u ≤ s by dsimp [s];linarith)
  have hκ := mul_le_mul (show -outerKappa a ≤ 81/64 by linarith only [outerKappa_floor a])
    hβ.2.1 hβ.1 (show (0:ℝ) ≤ 81/64 by norm_num)
  have hc₀ : 0 ≤ correctionWeight r := by
    unfold correctionWeight
    exact mul_nonneg (by change 0 ≤ 1-3*r; linarith) (by linarith)
  have hc₁ : correctionWeight r ≤ 1 := by unfold correctionWeight; nlinarith only [hr'.le,sq_nonneg r]
  have hr₂ : r^2 ≤ r/3 := by nlinarith only [mul_nonneg hr'.le (show 0 ≤ 1/3-r by linarith)]
  have hscale : 2*r+6*r^2 ≤ 4/3 := by linarith
  have hg' := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2*r+6*r^2 by positivity)
  have hl' := mul_le_mul_of_nonneg_left hL hu'
  have hU₁ : U ≤ 1 := by linarith
  have hterm : -(27/7) ≤ (3/7)*U*correctionL U V B := by linarith only [hl',hU₁]
  have hlast := mul_le_mul_of_nonneg_left hterm hc₀
  change outerKappa (a-u)-outerKappa a*topTailDerivative s u -
    (2*r+6*r^2)*correctionG U V B-correctionWeight r*((3/7)*U*correctionL U V B) ≤ _
  rw [hBr]
  linarith only [hκ,profileSlope_nonpos (a-u),hg',hscale,hlast,hc₁]

theorem physical_block_upper (w : ℝ → ℝ) {u v a b : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < u+v) (hsr : u+v ≤ a+b) (hr : a+b < 1/3) :
    physicalBlockDeficit w (1-u,1-v) (1-a,1-b) ≤ 6039/224 := by
  rw [physicalBlockDeficit_eq w hs (hs.trans_le hsr) hr]
  have h₁ := block_slope_upper hu hv ha hb hs hsr hr.le
  have h₂ := block_slope_upper hv hu hb ha (by linarith) (by linarith) (by linarith)
  linarith

end
end
end ShiftedAuction.Rows
