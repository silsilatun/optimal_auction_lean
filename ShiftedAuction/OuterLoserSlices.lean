import ShiftedAuction.OuterLoser
import ShiftedAuction.FinalReduction
import Mathlib.Tactic

/-! Insert the physical outer losing functional into the auction's first
bidder certificate. The weak Green identity has the exact weight function
and the exact functional used in the final optimality reduction. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Menu

def physicalSliceLaw (c : ℝ) (r : Option ℝ) (S : Bid → Bid → Allocation) (w : ℝ → ℝ) (z : Bid) :=
  HasSliceLaw (fun y => unshift c ((saleWeights c r S).first (y,z))) (physicalLoser w (bidPoint z))

theorem firstSlice_of_outer {c : ℝ} {r : Option ℝ} {S : Bid → Bid → Allocation} {w : ℝ → ℝ} {z : Bid}
    (law : physicalSliceLaw c r S w z) (hN : LoserNonpos (physicalLoser w (bidPoint z))) :
    Nonempty (SliceCertificate c (fun y => (saleWeights c r S).first (y,z))
      ((candidate c r).slice₁ (candidate_feasible c r) z)) := by
  refine ⟨⟨physicalLoser w (bidPoint z),law,hN,?_⟩⟩
  intro φ _ hφ
  exact physicalLoser_zero_on_loser w (fun y hy => hφ y (candidate_zero_on_loser c r hy).1)

theorem reserve_firstSlice_of_green {c : ℝ}
    (corner : ∀ᵐ z : Bid, total z ≤ interfaceLevel →
      Nonempty (SliceCertificate c (fun y => (saleWeights c (some (reserve c)) (reserveField c)).first (y,z))
        ((candidate c (some (reserve c))).slice₁ (candidate_feasible c (some (reserve c))) z)))
    (law : ∀ᵐ z : Bid, interfaceLevel < total z →
      physicalSliceLaw c (some (reserve c)) (reserveField c) outerWeight z) :
    firstSliceCondition c (some (reserve c)) (reserveField c) := by
  filter_upwards [corner,law,ae_avoid_levels (insert 1 (insert 2 interiorKnots))] with z hz hl hreg
  rcases le_or_gt (total z) interfaceLevel with h | h
  · exact hz h
  · simp only [Finset.mem_insert,not_or] at hreg
    have hhi : total z < 2 := lt_of_le_of_ne
      (by dsimp [total]; linarith [z.1.property.2,z.2.property.2]) hreg.2.1
    exact firstSlice_of_outer (hl h) (reserve_outer_loser_nonpos h.le hhi hreg.1 hreg.2.2 (hl h))

end
end ShiftedAuction.Rows
