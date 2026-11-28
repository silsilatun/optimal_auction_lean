module
public import ShiftedAuction.PackedBox
public import ShiftedAuction.TiePolynomial

namespace ShiftedAuction
public section
open BoxArithmetic

private abbrev firstExpr := piecePolynomial (1/8) (11/80) 0 (257/10)
private abbrev secondExpr := piecePolynomial (11/80) (3/20) (257/800) (37/2)
private abbrev thirdExpr := piecePolynomial (3/20) (13/80) (221/400) (27/2)
private abbrev fourthExpr := piecePolynomial (13/80) (7/40) (577/800) (99/10)
private abbrev fifthExpr := piecePolynomial (7/40) (19/100) (169/200) (27/4)
private abbrev sixthExpr := piecePolynomial (19/100) (1/5) (757/800) (43/8)
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/-- First rational transition interval. One evaluation of the integer numerator
checks the signs of all coefficients, including the boundary of the cube. -/
theorem first_piece_packed {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    0 ≤ (piecePolynomial (1/8) (11/80) 0 (257/10)).real x y z := by
  have hd : firstExpr.integerForm.num.grade.bounded ⟨31,7,6⟩ := by decide +kernel
  have h : firstExpr.integerForm.num.packedCheck = true := by decide +kernel
  exact firstExpr.nonneg_packed_cube hd h hx hy hz

private theorem second_piece_packed {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    0 ≤ (piecePolynomial (11/80) (3/20) (257/800) (37/2)).real x y z := by
  have hd : secondExpr.integerForm.num.grade.bounded ⟨31,7,6⟩ := by decide +kernel
  have hc : secondExpr.integerForm.num.packedCheck = true := by decide +kernel
  exact secondExpr.nonneg_packed_cube hd hc hx hy hz

private theorem third_piece_packed {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    0 ≤ (piecePolynomial (3/20) (13/80) (221/400) (27/2)).real x y z := by
  have hd : thirdExpr.integerForm.num.grade.bounded ⟨31,7,6⟩ := by decide +kernel
  have hc : thirdExpr.integerForm.num.packedCheck = true := by decide +kernel
  exact thirdExpr.nonneg_packed_cube hd hc hx hy hz

private theorem fourth_piece_packed {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    0 ≤ (piecePolynomial (13/80) (7/40) (577/800) (99/10)).real x y z := by
  have hd : fourthExpr.integerForm.num.grade.bounded ⟨31,7,6⟩ := by decide +kernel
  have hc : fourthExpr.integerForm.num.packedCheck = true := by decide +kernel
  exact fourthExpr.nonneg_packed_cube hd hc hx hy hz

private theorem fifth_piece_packed {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    0 ≤ (piecePolynomial (7/40) (19/100) (169/200) (27/4)).real x y z := by
  have hd : fifthExpr.integerForm.num.grade.bounded ⟨31,7,6⟩ := by decide +kernel
  have hc : fifthExpr.integerForm.num.packedCheck = true := by decide +kernel
  exact fifthExpr.nonneg_packed_cube hd hc hx hy hz

private theorem sixth_piece_packed {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    0 ≤ (piecePolynomial (19/100) (1/5) (757/800) (43/8)).real x y z := by
  have hd : sixthExpr.integerForm.num.grade.bounded ⟨31,7,6⟩ := by decide +kernel
  have hc : sixthExpr.integerForm.num.packedCheck = true := by decide +kernel
  exact sixthExpr.nonneg_packed_cube hd hc hx hy hz

/-- The three cube coordinates represent the level within one of the six
pieces and the two positions as fractions of that level. -/
theorem all_pieces_packed (t : ℚ × ℚ × ℚ × ℚ) (ht : t ∈ rationalPieces) {x y z : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    0 ≤ (piecePolynomial t.1 t.2.1 t.2.2.1 t.2.2.2).real x y z := by
  simp only [rationalPieces,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [first_piece_packed hx hy hz,second_piece_packed hx hy hz,
    third_piece_packed hx hy hz,fourth_piece_packed hx hy hz,
    fifth_piece_packed hx hy hz,sixth_piece_packed hx hy hz]

end
end ShiftedAuction
