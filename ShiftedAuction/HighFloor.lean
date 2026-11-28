module
public import ShiftedAuction.TopFloor
public import ShiftedAuction.BlockRowField
import Mathlib.Tactic

namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Rows

private theorem high_first (w : ℝ → ℝ) {h l : ℝ × ℝ}
    (hs : 1 < sumValue h) (hs' : sumValue h < 2) (hl : sumValue l ≤ sumValue h)
    (h₁ : h.1 ∈ Icc 0 1) (h₂ : h.2 ∈ Icc 0 1) (l₁ : l.1 ≤ 1) (l₂ : l.2 ≤ 1) :
    -interfaceInv ≤ (field w h l).1 := by
  by_cases ht : 1/3 ≤ rho l
  · exact top_f1_component_floor w hs hs' ht h₁ h₂ l₁ l₂
  have hr : 0 < rho l := sub_pos.mpr (hl.trans_lt hs')
  have hR := lt_of_not_ge ht
  have hwlo : 0 ≤ correctionWeight (rho l) := by
    unfold correctionWeight
    exact mul_nonneg (by linarith) (by linarith)
  have hwhi : correctionWeight (rho l) ≤ 1 := by
    unfold correctionWeight
    nlinarith only [hr.le,sq_nonneg (rho l)]
  have hwR : correctionWeight (rho l)*rho l ≤ 1/3 := by
    calc
      _ ≤ 1*rho l := mul_le_mul_of_nonneg_right hwhi hr.le
      _ ≤ _ := by simpa using hR.le
  have huo := div_nonneg (sub_nonneg.mpr h₁.2) hr.le
  have hvo := div_nonneg (sub_nonneg.mpr h₂.2) hr.le
  have huv : (1-h.1)/rho l + (1-h.2)/rho l ≤ 1 := by
    rw [← add_div,div_le_one hr]
    dsimp [rho,sumValue] at *; linarith
  have hB : (1-l.1)/rho l ∈ Icc 0 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr l₁) hr.le,(div_le_one hr).mpr ?_⟩
    unfold rho sumValue; linarith
  have hG := (correctionG_bounds huo hvo huv hB).1
  have he := mul_le_mul_of_nonneg_left hG (mul_nonneg hwlo hr.le)
  rw [field_block_first w hs' hr hR]
  change -interfaceInv ≤ topBaseEntry h l + _
  linarith only [top_base_bound hs hs' h₁ h₂ l₁ l₂,he,hwR,interfaceInv_bounds.1]

/-- Both components satisfy the required floor on every high-level bundle
pair with winner level strictly below 2, in either of the two loser regions. -/
theorem high_component_floor (w : ℝ → ℝ) {h l : ℝ × ℝ}
    (hs : 1 < sumValue h) (hs' : sumValue h < 2) (hl : sumValue l ≤ sumValue h)
    (h₁ : h.1 ∈ Icc 0 1) (h₂ : h.2 ∈ Icc 0 1) (l₁ : l.1 ≤ 1) (l₂ : l.2 ≤ 1) :
    -interfaceInv ≤ (field w h l).1 ∧ -interfaceInv ≤ (field w h l).2 := by
  have hh : sumValue h.swap = sumValue h := add_comm _ _
  have hll : sumValue l.swap = sumValue l := add_comm _ _
  have hr : 0 < rho l := sub_pos.mpr (hl.trans_lt hs')
  refine ⟨high_first w hs hs' hl h₁ h₂ l₁ l₂,?_⟩
  rw [← field_swap_fst w h l hr.ne']
  exact high_first w (hh ▸ hs) (hh ▸ hs') (by rw [hll,hh]; exact hl) h₂ h₁ l₂ l₁

end
end
end ShiftedAuction.OuterField
