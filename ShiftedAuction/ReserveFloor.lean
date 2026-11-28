import ShiftedAuction.RegularLevels
import ShiftedAuction.LinearFloor

noncomputable section
namespace ShiftedAuction
open MeasureTheory Menu OuterField

/-- On every bundle selected by the finite-reserve mechanism, both
components satisfy the allocation floor almost everywhere. -/
theorem reserve_floor {c : ℝ} (hc : criticalShift ≤ c) :
    ∀ᵐ p : Profile, BundleFloor c (some (reserve c)) (reserveField c) p := by
  apply reserve_floor_of_regular_lower hc
  intro h l hZ hs hK hl
  exact both_floors_below_one hZ.le hs hK h.1.property.1 h.2.property.1
    l.1.property.1 l.2.property.1 hl.1 hl.2.1 hl.2.2

end ShiftedAuction
