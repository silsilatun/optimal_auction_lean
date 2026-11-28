import ShiftedAuction.Certificate
import ShiftedAuction.CornerTraces
import ShiftedAuction.OuterField
import ShiftedAuction.ReserveRevenue
import ShiftedAuction.Cells

/-! The physical winner fields and the component bounds for the reserve menu. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory Menu Sale

def mustSellField (h l : Bid) : Allocation :=
  OuterField.field tableWeight (bidPoint h) (bidPoint l)

def reserveField (c : ℝ) (h l : Bid) : Allocation :=
  if total h ≤ interfaceLevel then
    Boundary.cornerField interfaceLevel (reserve c) (total h) h.1 (total l)
  else OuterField.field outerWeight (bidPoint h) (bidPoint l)

private theorem winning_bundle_levels {r : ℝ} {p : Profile} {a : Sale}
    (h : winner (some r) p = some a) :
    soldMax p = soldScore a p ∧ r < soldScore a p ∧ total p.1 ≤ soldScore a p ∧
      total p.2 ≤ soldScore a p := by
  have hm := score_winner (some r) p
  have hr : ¬ soldMax p ≤ r := by
    intro hf
    simp [winner,hf] at h
  rw [h] at hm
  change soldScore a p = max (soldMax p) r at hm
  rw [max_eq_left (le_of_not_ge hr)] at hm
  rw [hm]
  exact ⟨rfl,lt_of_not_ge hr,soldScore_le p bundle₁,soldScore_le p bundle₂⟩

/-- Once outside the interface the outstanding floor is needed only on sold bundles.
The inner region is discharged for the actual allocation including all its ties. -/
theorem reserve_bundle_floor {c : ℝ} (hc : criticalShift ≤ c) (p : Profile)
    (hout : ∀ h l : Bid, (h,l) = p ∨ (l,h) = p →
      interfaceLevel < total h → l ∈ loserPolygon h → max (reserve c) (total l) ≤ total h →
      -c ≤ (OuterField.field outerWeight (bidPoint h) (bidPoint l)).1 ∧
      -c ≤ (OuterField.field outerWeight (bidPoint h) (bidPoint l)).2) :
    BundleFloor c (some (reserve c)) (reserveField c) p := by
  have getFloor (h l : Bid) (hp : (h,l) = p ∨ (l,h) = p)
      (hl : l ∈ loserPolygon h) (hs : max (reserve c) (total l) ≤ total h) :
      -c ≤ (reserveField c h l).1 ∧ -c ≤ (reserveField c h l).2 := by
    by_cases hz : total h ≤ interfaceLevel
    · simpa only [reserveField,if_pos hz] using Boundary.cornerField_floor hc hs (h.1:ℝ)
    · simpa only [reserveField,if_neg hz] using hout h l hp (lt_of_not_ge hz) hl hs
  constructor
  · intro hw
    obtain ⟨hm,he,_,hl⟩ := winning_bundle_levels hw
    have hcell := (soldMax_le_opponent_iff p.2 p.1).mp ((soldMax_swap p.1 p.2).trans hm).le
    exact getFloor _ _ (Or.inl rfl) hcell (max_le he.le hl)
  · intro hw
    obtain ⟨hm,he,hl,_⟩ := winning_bundle_levels hw
    have hcell := (soldMax_le_opponent_iff p.1 p.2).mp hm.le
    exact getFloor _ _ (Or.inr rfl) hcell (max_le he.le hl)

end ShiftedAuction
