module
public import ShiftedAuction.BlockEdgeGrid
import Mathlib.Tactic

/-! Integer slices of the right-edge polynomial. Each equality is an independent
two-variable identity. -/
namespace ShiftedAuction.Rows.EdgePolynomial
@[expose] public section

set_option maxHeartbeats 4000000 in
theorem sample16 (b c : ℝ) : expanded 16 b c = positiveForm 16 b c := by
  unfold expanded homogeneous primitiveH profileH slopeH positiveForm h0 h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13 h14 h15 h16
  ring

end
end ShiftedAuction.Rows.EdgePolynomial
