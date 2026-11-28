import ShiftedAuction.Mechanism

/-! On every bundle-loser or no-sale cell the corresponding truthful utility vanishes. -/
noncomputable section
namespace ShiftedAuction
open Menu Sale

private theorem opponent_le_outside (r : Option ℝ) (z : Bid) : total z ≤ outside r z := by
  cases r with
  | none => exact le_rfl
  | some e => exact le_max_left _ _

private theorem best_eq_reserve_on_no_sale {e : ℝ} {p : Profile}
    (hw : winner (some e) p = none) :
    best (some e) p = e ∧ outside (some e) p.1 = e ∧ outside (some e) p.2 = e := by
  have hm := score_winner (some e) p
  rw [hw] at hm
  have he : best (some e) p = e := hm.symm
  have ho := outside_le_best (some e) p
  rw [he] at ho
  exact ⟨he,le_antisymm ho.1 (le_max_right _ _),le_antisymm ho.2 (le_max_right _ _)⟩

theorem candidate_no_sale_utility (c : ℝ) {e : ℝ} {p : Profile}
    (hw : winner (some e) p = none) :
    (candidate c (some e)).utility₁ c p.1 p = 0 ∧
    (candidate c (some e)).utility₂ c p.2 p = 0 := by
  obtain ⟨hb,h₁,h₂⟩ := best_eq_reserve_on_no_sale hw
  simp [candidate_utility₁,candidate_utility₂,hb,h₁,h₂]

theorem candidate_bundle_loser₁ (c : ℝ) {r : Option ℝ} {p : Profile}
    (hw : winner r p = some bundle₂) : (candidate c r).utility₁ c p.1 p = 0 := by
  have hb := score_winner r p
  rw [hw] at hb
  have he : total p.2 = best r p := hb
  rw [candidate_utility₁,sub_eq_zero]
  exact le_antisymm (he ▸ opponent_le_outside r p.2) (outside_le_best r p).2

theorem candidate_bundle_loser₂ (c : ℝ) {r : Option ℝ} {p : Profile}
    (hw : winner r p = some bundle₁) : (candidate c r).utility₂ c p.2 p = 0 := by
  have hb := score_winner r p
  rw [hw] at hb
  have he : total p.1 = best r p := hb
  rw [candidate_utility₂,sub_eq_zero]
  exact le_antisymm (he ▸ opponent_le_outside r p.1) (outside_le_best r p).1

end ShiftedAuction
