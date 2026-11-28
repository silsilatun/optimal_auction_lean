import ShiftedAuction.WinnerCap
import ShiftedAuction.PhysicalCells

namespace ShiftedAuction.Menu
noncomputable section
open Set Filter MeasureTheory Topology Boundary OuterField

theorem upper_cap_sides (z : Bid) {s : ℝ} (hs : 5/3≤s) :
    winnerLower z s=s-1 ∧ winnerUpper z s=1 := by
  have ha := z.1.property.2
  have hb := z.2.property.2
  constructor
  · apply max_eq_right
    rw [max_le_iff]
    constructor <;> linarith
  · apply min_eq_left
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,max_le_iff]
    constructor <;> linarith

/-- The omitted part of the winning polygon is exactly the upper cap. -/
theorem integral_winner_cap (z : Bid) {t : ℝ} (ht : 5/3≤t) (ht' : t≤2)
    (f : ℝ×ℝ→ℝ) (hf : IntegrableOn f (levelCell t 2 (winnerLower z) (winnerUpper z))) :
    (∫ q in levelCell t 2 (winnerLower z) (winnerUpper z), f q) =
    capBulk (fun s x => f (x,s-x)) t := by
  rw [integral_levelCell ht' (by unfold winnerLower; fun_prop) (by unfold winnerUpper; fun_prop)
    (fun s hs => by rw [(upper_cap_sides z (ht.trans hs.1.le)).1,(upper_cap_sides z (ht.trans hs.1.le)).2]; linarith [hs.2]) hf]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht'] at hs
  obtain ⟨hL,hR⟩ := upper_cap_sides z (ht.trans hs.1)
  simp only [hL,hR,capLevel]

end
end ShiftedAuction.Menu
