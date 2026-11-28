module
public import ShiftedAuction.HighFloor
public import ShiftedAuction.RadialRows
import Mathlib.Tactic

/-! Uniform control of the corrected high field, and the precise order of
the integrable singularity at the origin in the must-sell field. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Rows

private theorem high_upper (w : ℝ → ℝ) {h l : ℝ × ℝ}
    (hs : 1 < sumValue h) (hs' : sumValue h < 2) (hl : sumValue l ≤ sumValue h)
    (h₁ : h.1 ∈ Icc 0 1) (h₂ : h.2 ∈ Icc 0 1) (l₁ : l.1 ≤ 1) (l₂ : l.2 ≤ 1) :
    (field w h l).1 ≤ 3 := by
  let σ := 2-sumValue h
  have hσ : 0 < σ := sub_pos.mpr hs'
  have hv : σ ≤ 1 := by dsimp [σ]; linarith
  have ha := topTail_bounds hσ hv (sub_nonneg.mpr h₁.2)
    (show 1-h.1 ≤ σ by dsimp [σ,sumValue]; linarith [h₂.2])
  have hb := topTail_bounds hσ hv (sub_nonneg.mpr h₂.2)
    (show 1-h.2 ≤ σ by dsimp [σ,sumValue]; linarith [h₁.2])
  have hn := div_nonneg (mul_nonneg hσ.le (profile_nonneg_all (1-h.2))) (primitive_pos hσ).le
  have hk := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁.2) (profileSlope_nonpos (h.2-l.2))
  have ht := mul_nonneg (profile_nonneg_all (1-l.1)) ha.1
  have hj := mul_le_mul_of_nonneg_left (show topTailDerivative σ (1-h.2)-
    σ*outerProfile (1-h.2)/outerPrimitive σ ≤ 1 by linarith) (profile_nonneg_all (1-l.2))
  have hbase : topBaseEntry h l ≤ 7/4 := by
    unfold topBaseEntry
    linarith only [h₁.2,hk,ht,hj,profile_le_quarter (sub_nonneg.mpr l₂),
      profile_mirror (h.1-l.1),profile_nonneg_all (-(h.1-l.1))]
  by_cases hc : 1/3 ≤ rho l
  · rw [top_field_first w hs hs' hc]
    exact hbase.trans (by norm_num)
  have hr : 0 < rho l := sub_pos.mpr (hl.trans_lt hs')
  have hR := lt_of_not_ge hc
  have hU := div_nonneg (sub_nonneg.mpr h₁.2) hr.le
  have hV := div_nonneg (sub_nonneg.mpr h₂.2) hr.le
  have hUV : (1-h.1)/rho l + (1-h.2)/rho l ≤ 1 := by
    rw [← add_div,div_le_one hr]; dsimp [rho,sumValue] at *; linarith
  have hB : (1-l.1)/rho l ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr l₁) hr.le,
    (div_le_one hr).mpr (by unfold rho sumValue; linarith)⟩
  have hW : 0 ≤ correctionWeight (rho l) := mul_nonneg (by linarith) (by linarith)
  have hW' : correctionWeight (rho l) ≤ 1 := by
    unfold correctionWeight; nlinarith only [sq_nonneg (rho l),hr.le]
  have hG := mul_le_mul_of_nonneg_left (correctionG_bounds hU hV hUV hB).2 (mul_nonneg hW hr.le)
  have hscale := mul_le_mul_of_nonneg_right hW' hr.le
  rw [field_block_first w hs' hr hR]
  change topBaseEntry h l + _ ≤ _
  linarith only [hbase,hG,hscale,hR]

theorem high_norm_le (w : ℝ → ℝ) {h l : ℝ × ℝ}
    (hs : 1 < sumValue h) (hs' : sumValue h < 2) (hl : sumValue l ≤ sumValue h)
    (h₁ : h.1 ∈ Icc 0 1) (h₂ : h.2 ∈ Icc 0 1) (l₁ : l.1 ≤ 1) (l₂ : l.2 ≤ 1) :
    ‖field w h l‖ ≤ 8 := by
  have hh : sumValue h.swap = sumValue h := add_comm _ _
  have hll : sumValue l.swap = sumValue l := add_comm _ _
  have hr : 0 < rho l := sub_pos.mpr (hl.trans_lt hs')
  have lo := high_component_floor w hs hs' hl h₁ h₂ l₁ l₂
  have a := high_upper w hs hs' hl h₁ h₂ l₁ l₂
  have b := high_upper w (hh ▸ hs) (hh ▸ hs') (by rw [hll,hh]; exact hl) h₂ h₁ l₂ l₁
  rw [field_swap_fst w h l hr.ne'] at b
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
  exact ⟨⟨by linarith [lo.1,interfaceInv_bounds.2],by linarith⟩,
    ⟨by linarith [lo.2,interfaceInv_bounds.2],by linarith⟩⟩

theorem radial_norm_le {x y : ℝ} {l : ℝ × ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x+y) (ht : x+y < 1/8) (hl : 1/3 ≤ rho l) :
    ‖field tableWeight (x,y) l‖ ≤ 2+(x+y)⁻¹ := by
  have hpos := sq_pos_of_pos hs
  have hc (t : ℝ) (h : 0 ≤ t) (h' : t ≤ x+y) :
      |t*radialCoefficient (x+y)| ≤ 2+(x+y)⁻¹ := by
    have hh := div_le_div_of_nonneg_right h' hpos.le
    have he : (x+y)/(x+y)^2 = (x+y)⁻¹ := by field_simp
    rw [he] at hh
    rw [radialCoefficient, mul_sub, mul_one_div, abs_le]
    constructor <;> linarith [div_nonneg h hpos.le,inv_nonneg.mpr hs.le]
  rw [field_on_radial hs ht hl,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨hc _ hx (by linarith),hc _ hy (by linarith)⟩

end
end
end ShiftedAuction.OuterField
