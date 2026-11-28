module
public import ShiftedAuction.BlockEdgeGrid
import Mathlib.Tactic

namespace ShiftedAuction.Rows.EdgePolynomial
@[expose] public section

set_option maxHeartbeats 4000000 in
theorem sample_eleven (b c : ℝ) : expanded 11 b c = positiveForm 11 b c := by
  unfold expanded homogeneous primitiveH profileH slopeH positiveForm h0 h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13 h14 h15 h16
  ring

end
end ShiftedAuction.Rows.EdgePolynomial
