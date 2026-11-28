import ShiftedAuction.LosingUtility

/-! Closed losing polygons include the interfaces where the menu breaks a tie.
The candidate's utility on those interfaces matters to signed line measures. -/
noncomputable section
namespace ShiftedAuction.Menu
open Sale

def loserPolygon (z : Bid) : Set Bid := {y | total y ≤ total z ∧
    (y.1:ℝ) ≤ z.1+1/3 ∧ (y.2:ℝ) ≤ z.2+1/3}

theorem soldMax_le_opponent_iff (y z : Bid) :
    soldMax (y,z) ≤ total z ↔ y ∈ loserPolygon z := by
  simp only [soldMax,bundleMax,splitMax,soldScore,max_le_iff,le_refl,and_true,
    loserPolygon,Set.mem_setOf_eq,total]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁,by linarith,by linarith⟩

theorem soldMax_swap (y z : Bid) : soldMax (z,y) = soldMax (y,z) := by
  simp only [soldMax,bundleMax,splitMax,soldScore]
  congr 1
  · exact max_comm _ _
  · rw [add_comm (z.1:ℝ) (y.2:ℝ),add_comm (z.2:ℝ) (y.1:ℝ),max_comm]

theorem candidate_zero_on_loser (c : ℝ) (r : Option ℝ) {y z : Bid} (hy : y ∈ loserPolygon z) :
    (candidate c r).utility₁ c y (y,z) = 0 ∧ (candidate c r).utility₂ c y (z,y) = 0 := by
  have h := le_antisymm ((soldMax_le_opponent_iff y z).mpr hy) (soldScore_le (y,z) bundle₂)
  rw [candidate_utility₁ c r (y,z),candidate_utility₂ c r (z,y)]
  have h' := (soldMax_swap y z).trans h
  cases r <;> simp [best,outside,h,h']

theorem soldWinner_split₁₂_iff (y z : Bid) :
    soldWinner (y,z) = split₁₂ ↔ (z.1:ℝ)+1/3 < y.1 ∧ (y.2:ℝ)+1/3 < z.2 := by
  have split_gt (h : (z.1:ℝ)+1/3 < y.1 ∧ (y.2:ℝ)+1/3 < z.2) :
      soldScore split₂₁ (y,z) ≤ soldScore split₁₂ (y,z) ∧
      bundleMax (y,z) < soldScore split₁₂ (y,z) := by
    simp only [bundleMax,soldScore,total,max_lt_iff]
    exact ⟨by linarith [h.1,h.2],by linarith [h.2],by linarith [h.1]⟩
  constructor
  · intro hw
    have hmax := soldWinner_score (y,z)
    rw [hw] at hmax
    have hn : ¬ splitMax (y,z) ≤ bundleMax (y,z) := by
      intro he
      simp only [soldWinner,if_pos he] at hw
      split at hw <;> contradiction
    have hb : bundleMax (y,z) < soldScore split₁₂ (y,z) := by
      rw [hmax,soldMax,max_eq_right (le_of_not_ge hn)]
      exact lt_of_not_ge hn
    simp only [bundleMax,soldScore,total,max_lt_iff] at hb
    exact ⟨by linarith [hb.2],by linarith [hb.1]⟩
  · intro h
    obtain ⟨hle,hlt⟩ := split_gt h
    have hm : splitMax (y,z) = soldScore split₁₂ (y,z) := max_eq_left hle
    simp [soldWinner,hm,hlt.not_ge,hle]

theorem soldWinner_split₂₁_iff (y z : Bid) :
    soldWinner (y,z) = split₂₁ ↔ (y.1:ℝ)+1/3 < z.1 ∧ (z.2:ℝ)+1/3 < y.2 := by
  constructor
  · intro hw
    have hmax := soldWinner_score (y,z)
    rw [hw] at hmax
    have hn : ¬ splitMax (y,z) ≤ bundleMax (y,z) := by
      intro he
      simp only [soldWinner,if_pos he] at hw
      split at hw <;> contradiction
    have hb : bundleMax (y,z) < soldScore split₂₁ (y,z) := by
      rw [hmax,soldMax,max_eq_right (le_of_not_ge hn)]
      exact lt_of_not_ge hn
    simp only [bundleMax,soldScore,total,max_lt_iff] at hb
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  · rintro ⟨h₁,h₂⟩
    have hlt : soldScore split₁₂ (y,z) < soldScore split₂₁ (y,z) := by
      simp only [soldScore]; linarith
    have hb : bundleMax (y,z) < soldScore split₂₁ (y,z) := by
      simp only [bundleMax,soldScore,total,max_lt_iff]
      exact ⟨by linarith,by linarith⟩
    simp [soldWinner,splitMax,max_eq_right hlt.le,hlt.not_ge,hb.not_ge]

end ShiftedAuction.Menu
