module
public import ShiftedAuction.TableDomain
public import ShiftedAuction.PackedTie

namespace ShiftedAuction
public section

theorem table_tieSlack_nonneg {piece : TransitionPiece} (hpiece : piece ∈ transitionPieces)
    {s p q : ℝ} (hlo : piece.lower ≤ s) (hhi : s ≤ piece.upper)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s) :
    0 ≤ mixingSlack s p q (piece.weight s) piece.slope :=
  table_tieSlack_of_cube_bounds all_pieces_packed hpiece hlo hhi hp hp' hq hq'

end
end ShiftedAuction
