module
public import ShiftedAuction.BlockSigns
public import ShiftedAuction.BlockRowDeficit
public import ShiftedAuction.BlockRowUpper
import Mathlib.Tactic

/-! Bounds on the divergence deficit of the actual differentiated upper-corner field. -/
namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open OuterField Set

theorem physical_block_lower (w : ℝ → ℝ) (h l : ℝ × ℝ)
    (hh₁ : h.1 ≤ 1) (hh₂ : h.2 ≤ 1) (hl₁ : l.1 ≤ 1) (hl₂ : l.2 ≤ 1)
    (hs : sumValue h < 2) (hlose : sumValue l ≤ sumValue h) (hR : rho l < 1/3) :
    1/152 ≤ physicalBlockDeficit w h l :=
  physical_block_lower_of_floor BlockDensity.momentFloor_lower w h l hh₁ hh₂ hl₁ hl₂ hs hlose hR

theorem physical_block_bounds (w : ℝ → ℝ) {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < u+v) (hsr : u+v ≤ a+b) (hr : a+b < 1/3) :
    physicalBlockDeficit w (1-u,1-v) (1-a,1-b) ∈ Icc (1/152) (6039/224) := by
  refine ⟨physical_block_lower w _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    physical_block_upper w hu hv ha hb hs hsr hr⟩ <;> dsimp [sumValue,rho] <;> linarith

end
end
end ShiftedAuction.Rows
