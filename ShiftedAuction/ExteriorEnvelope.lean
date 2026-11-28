module
public import ShiftedAuction.FieldCompactBounds
public import ShiftedAuction.FieldEnvelope
public import ShiftedAuction.WeightSlopes
import Mathlib.Tactic

namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Rows

/-- One constant controls both fields outside the radial and clipped
corner regions, across all regular open winner levels. -/
theorem exterior_norm_bound : ∃ K : ℝ, 8 ≤ K ∧
    ∀ (w : ℝ → ℝ) (h l : ℝ × ℝ), 1/8 ≤ sumValue h → sumValue h < 2 → sumValue h ≠ 1 →
      sumValue l ≤ sumValue h → h.1 ∈ Icc 0 1 → h.2 ∈ Icc 0 1 →
      l.1 ∈ Icc 0 1 → l.2 ∈ Icc 0 1 → hasBoundedWeight w (sumValue h) → ‖field w h l‖ ≤ K := by
  obtain ⟨A,hA⟩ := low_compact_bound
  obtain ⟨B,hB⟩ := middle_compact_bound
  let K := max 8 (max A B)
  have h₈ : 8 ≤ K := le_max_left .. 
  have ha : A ≤ K := (le_max_left A B).trans (le_max_right ..)
  have hb : B ≤ K := (le_max_right A B).trans (le_max_right ..)
  refine ⟨K,h₈,?_⟩
  intro w h l hs ht hcut hlose h₁ h₂ l₁ l₂ hw
  rcases lt_or_gt_of_ne hcut with hsmall | hhigh
  · have bound (u v : ℝ × ℝ) (hsu : sumValue u = sumValue h) (hsv : sumValue v = sumValue l)
        (u₁ : u.1 ∈ Icc 0 1) (u₂ : u.2 ∈ Icc 0 1) (v₁ : v.1 ∈ Icc 0 1) (v₂ : v.2 ∈ Icc 0 1) :
        |(field w u v).1| ≤ K := by
      by_cases hm : 1/3 ≤ sumValue h
      · exact (hB w u v (hsu ▸ hm) (hsu ▸ hsmall)
          (by unfold rho; rw [hsv]; linarith) u₁ u₂ v₁ v₂).trans hb
      obtain ⟨hW,d,hd,hD⟩ := hw
      have he : sumValue h-u.1 = u.2 := by rw [← hsu]; unfold sumValue; ring
      have hlv : v.1+v.2 ≤ sumValue h := hsv.trans_le hlose
      have h₀ : 0 < sumValue h := by linarith
      have hT := lt_of_not_ge hm
      have eqn := low_field_first w h₀ hT
        (show u.1 ∈ Icc 0 (sumValue h) from ⟨u₁.1,by linarith [u₂.1]⟩)
        (show v.1 ∈ Icc 0 (sumValue h) from ⟨v₁.1,by linarith [v₂.1]⟩)
        (show v.2 ∈ Icc 0 (sumValue h) from ⟨v₂.1,by linarith [v₁.1]⟩) hD
      rw [he] at eqn
      rw [show (field w u v).1 = _ from eqn]
      exact (hA _ _ _ _ _ _ ⟨hs,hT.le⟩ u₁ v₁ v₂ hW hd).trans ha
    have ha₁ := bound h l rfl rfl h₁ h₂ l₁ l₂
    have ha₂ := bound h.swap l.swap (add_comm _ _) (add_comm _ _) h₂ h₁ l₂ l₁
    rw [field_swap_fst w h l (sub_pos.mpr (hlose.trans_lt ht)).ne'] at ha₂
    exact max_le ha₁ ha₂
  · exact (high_norm_le w hhigh ht hlose h₁ h₂ l₁.2 l₂.2).trans h₈

end
end
end ShiftedAuction.OuterField
