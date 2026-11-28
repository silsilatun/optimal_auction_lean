module
public import ShiftedAuction.BlockRightScale
public import ShiftedAuction.BlockEdgeInterpolation
public import ShiftedAuction.BlockEdgeLow
public import ShiftedAuction.BlockEdgeMid
public import ShiftedAuction.BlockEdgeSample
public import ShiftedAuction.BlockEdgeHigh
import Mathlib.Tactic

/-! Positivity of the right edge on the entire corrected block. -/
namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open EdgePolynomial

private theorem full_grid (a b c : ℝ) : expanded a b c = positiveForm a b c := by
  apply checkBySections
  intro i
  fin_cases i
  · change expanded ((0:ℕ):ℝ) b c = positiveForm ((0:ℕ):ℝ) b c
    simpa only [Nat.cast_zero] using sample0 b c
  · change expanded ((1:ℕ):ℝ) b c = positiveForm ((1:ℕ):ℝ) b c
    simpa only [Nat.cast_one] using sample1 b c
  · exact sample2 b c
  · exact sample3 b c
  · exact sample4 b c
  · exact sample5 b c
  · exact sample6 b c
  · exact sample7 b c
  · exact sample8 b c
  · exact sample9 b c
  · exact sample10 b c
  · exact sample_eleven b c
  · exact sample12 b c
  · exact sample13 b c
  · exact sample14 b c
  · exact sample15 b c
  · exact sample16 b c
  · exact sample17 b c

theorem blockRight_nonneg {r s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hxs : x ≤ s)
    (hsr : s ≤ r) (hr : r ≤ 1/3) : 0 ≤ blockRight r s x := by
  have hr' := hs.trans_le hsr
  have H := homogeneous_nonneg_of_grid full_grid (a:=3*x) (b:=3*s) (c:=3*r) (t:=1)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [normalized_right hs (hsr.trans hr) hr'] at H
  have hpos := bandPrimitive_pos_small hs (hsr.trans hr)
  have hI : bandPrimitive s = (3*s)*primitiveH (3*s) 1/384 := by unfold bandPrimitive primitiveH; ring
  have hJ : primitiveH (3*s) 1 ≠ 0 := by
    intro he
    rw [hI,he,mul_zero,zero_div] at hpos
    exact (lt_irrefl _ hpos)
  exact (mul_nonneg_iff_of_pos_left (show 0 < 8064*(3*r)*(3*s)*(primitiveH (3*s) 1)^2 by
    have hsq := sq_pos_of_ne_zero hJ
    positivity)).mp H

end
end
end ShiftedAuction.Rows
