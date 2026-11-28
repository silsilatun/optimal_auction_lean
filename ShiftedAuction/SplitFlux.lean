import ShiftedAuction.CornerRectangle
import ShiftedAuction.Cells

/-! Divergence 3 on the split-sale rectangles, with the four oriented traces. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory

def splitEntry (q x : ℝ) := 3*x/2-q/2

/-- q is the fixed allocation on the cell. Taking q=(1,0) or q=(0,1)
gives the two single-item outcomes of the auction. -/
theorem split_rectangle_flux {a b c d : ℝ} (ha : a ≤ b) (hb : c ≤ d)
    (q : Allocation) {v : ℝ × ℝ → ℝ} (hv : LocallyLipschitz v) :
    (∫ x in a..b, ∫ y in c..d, splitEntry q.1 x * deriv (fun t => v (t,y)) x +
      splitEntry q.2 y * deriv (fun t => v (x,t)) y) =
      (∫ y in c..d, splitEntry q.1 b*v (b,y) - splitEntry q.1 a*v (a,y)) +
      (∫ x in a..b, splitEntry q.2 d*v (x,d) - splitEntry q.2 c*v (x,c)) -
      ∫ x in a..b, ∫ y in c..d, 3*v (x,y) := by
  have hd (k x : ℝ) : HasDerivAt (splitEntry k) (3/2) x := by
    convert (((hasDerivAt_id x).const_mul 3).div_const 2).sub_const (k/2) using 1
    · rfl
    · norm_num
  have h := Boundary.rectangle_flux ha hb (P:=fun z => splitEntry q.1 z.1)
    (Q:=fun z => splitEntry q.2 z.2) (D₁:=fun _ => 3/2) (D₂:=fun _ => 3/2)
    hv (by unfold splitEntry; fun_prop) (by unfold splitEntry; fun_prop)
    continuous_const continuous_const (fun _ _ x _ => (hd _ x).deriv) (fun _ _ y _ => (hd _ y).deriv)
  simpa only [show (3/2:ℝ)+3/2=3 by norm_num] using h

theorem split_axis_and_outer_traces :
    splitEntry 0 0 = 0 ∧ splitEntry 1 1 = 1 := by norm_num [splitEntry]

theorem split_face_traces (t : ℝ) :
    splitEntry 1 (t+1/3) = 3*t/2 ∧ splitEntry 0 t = 3*t/2 := by
  constructor <;> unfold splitEntry <;> ring

end ShiftedAuction
