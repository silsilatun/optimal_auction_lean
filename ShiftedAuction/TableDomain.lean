module
public import ShiftedAuction.TiePolynomial

/-! Return from the three unit-cube coordinates to the winning level and the
two diagonal positions in the auction. -/
namespace ShiftedAuction
public section
open BoxArithmetic

theorem table_tieSlack_of_cube_bounds (hcube : ∀ (t : ℚ × ℚ × ℚ × ℚ), t ∈ rationalPieces →
    ∀ {x y z : ℝ}, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
    0 ≤ (piecePolynomial t.1 t.2.1 t.2.2.1 t.2.2.2).real x y z)
    {piece : TransitionPiece} (hpiece : piece ∈ transitionPieces)
    {s p q : ℝ} (hlo : piece.lower ≤ s) (hhi : s ≤ piece.upper)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s) :
    0 ≤ mixingSlack s p q (piece.weight s) piece.slope := by
  have hspan : 0 < piece.lower ∧ piece.lower < piece.upper ∧ piece.upper ≤ 1/3 := by
    simp only [transitionPieces,List.mem_cons,List.not_mem_nil,or_false] at hpiece
    rcases hpiece with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hs := hspan.1.trans_le hlo
  have hi := bandPrimitive_pos_small hs (hhi.trans hspan.2.2)
  rw [← pieces_agree,List.mem_map] at hpiece
  obtain ⟨⟨a,b,w,L⟩,ht,rfl⟩ := hpiece
  change (a:ℝ) ≤ s at hlo
  change s ≤ (b:ℝ) at hhi
  have hab : (0:ℝ) < b-a := sub_pos.mpr hspan.2.1
  have hx : (s-a)/((b:ℝ)-a) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hlo) hab.le,(div_le_one hab).mpr (by linarith)⟩
  have h := hcube (a,b,w,L) ht hx
    (⟨div_nonneg hp hs.le,(div_le_one hs).mpr hp'⟩ : p/s ∈ Set.Icc 0 1)
    (⟨div_nonneg hq hs.le,(div_le_one hs).mpr hq'⟩ : q/s ∈ Set.Icc 0 1)
  rw [evalPiece] at h
  dsimp only at h
  rw [show (a:ℝ)+(b-a)*((s-a)/(b-a)) = s by field_simp [hab.ne']; ring,
    div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne'] at h
  rw [← blendNum_eq hs.ne' hi.ne'] at h
  exact (mul_nonneg_iff_of_pos_right (mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos hi))).mp h

end
end ShiftedAuction
