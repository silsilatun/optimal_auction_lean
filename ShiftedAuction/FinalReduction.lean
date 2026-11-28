import ShiftedAuction.Fields
import ShiftedAuction.Symmetry

/-! Revenue comparison for the reserve menu from its first-bidder slice certificates. -/
noncomputable section
open MeasureTheory
namespace ShiftedAuction

def firstSliceCondition (c : ℝ) (r : Option ℝ) (S : Bid → Bid → Allocation) : Prop :=
  ∀ᵐ z : Bid, Nonempty (SliceCertificate c (fun y => (saleWeights c r S).first (y,z))
    ((candidate c r).slice₁ (candidate_feasible c r) z))

theorem reserve_of_first_slices {c : ℝ} (hc : criticalShift ≤ c)
    (hi : Integrable (saleWeights c (some (reserve c)) (reserveField c)).first volume)
    (hs : firstSliceCondition c (some (reserve c)) (reserveField c))
    (hf : ∀ᵐ p : Profile, BundleFloor c (some (reserve c)) (reserveField c) p) :
    RevenueOptimal c (mstar c) ∧ (mstar c).revenue =
      2*c+637/810+(reserve c)^3/12+3*(reserve c)^5/40 := by
  have hn : (5/4:ℝ) ≤ c := by linarith [interfaceInv_bounds.1,interfaceInv_lt_criticalShift]
  exact ⟨optimal_of_certificate (by linarith) _ _
    (certificate_of_first_slices c _ _ hi hs) hf,mstar_revenue hn⟩

end ShiftedAuction
