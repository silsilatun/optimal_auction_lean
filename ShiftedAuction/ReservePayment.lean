import ShiftedAuction.CandidateRevenue

/-! Difference in realized payments from adding the no-sale outcome to the common menu. -/
noncomputable section
namespace ShiftedAuction
open Menu Sale

def gap (e t : ℝ) := max (e-t) 0
def lowPair (e : ℝ) : Set Profile := {p | total p.1 ≤ e ∧ total p.2 ≤ e}

private theorem outside_gap (e : ℝ) (y : Bid) :
    outside (some e) y = total y + gap e (total y) := by
  simp only [outside, gap]
  grind

private theorem sold_diff (c e : ℝ) (p : Profile) (a : Sale) :
    price₁ c (some e) p.2 (some a) + price₂ c (some e) p.1 (some a) -
    (price₁ c none p.2 (some a) + price₂ c none p.1 (some a)) =
    gap e (total p.1) + gap e (total p.2) := by
  cases a <;> simp only [price₁, price₂, outside_gap] <;> simp only [outside] <;> ring

private theorem low_sold_payment {e : ℝ} (he : e ≤ 1/3) (c : ℝ) (p : Profile)
    (hz : total p.2 ≤ e) :
    (candidate c none).t₁ p + (candidate c none).t₂ p = 2*c+min (total p.1) (total p.2) := by
  have hb : splitMax p ≤ bundleMax p := by
    apply le_trans (b := total p.1)
    · unfold splitMax
      apply max_le <;> simp only [soldScore, total] <;>
        dsimp [total] at hz <;> linarith [p.1.1.property.1, p.1.2.property.1,
          p.2.1.property.1, p.2.2.property.1]
    · exact le_max_left _ _
  change price₁ c none p.2 (some (soldWinner p)) + price₂ c none p.1 (some (soldWinner p)) = _
  simp only [soldWinner, if_pos hb, soldScore]
  split_ifs <;> simp only [price₁, price₂, outside] <;> grind

theorem reserve_payment_difference (c : ℝ) {e : ℝ} (he : e ≤ 1/3) (p : Profile) :
    (candidate c (some e)).t₁ p + (candidate c (some e)).t₂ p -
    ((candidate c none).t₁ p + (candidate c none).t₂ p) =
    gap e (total p.1) + gap e (total p.2) -
      (2*c+e)*(lowPair e).indicator (fun _ => (1:ℝ)) p -
      gap e (max (total p.1) (total p.2)) := by
  classical
  by_cases hl : p ∈ lowPair e
  · have ⟨hy,hz⟩ := hl
    have hw := (winner_none_iff e he p).mpr ⟨hy,hz⟩
    rw [low_sold_payment he c p hz, Set.indicator_of_mem hl]
    change price₁ c (some e) p.2 (winner (some e) p) + price₂ c (some e) p.1 (winner (some e) p)
      - _ = _
    rw [hw]
    simp only [price₁, price₂, outside, Option.getD_some, max_eq_right hy, max_eq_right hz, gap]
    grind
  · have hn : ¬ soldMax p ≤ e := by
      intro h
      apply hl
      exact (winner_none_iff e he p).mp (by simp [winner,h])
    have hg : gap e (max (total p.1) (total p.2)) = 0 := by
      apply max_eq_right
      apply sub_nonpos.mpr
      by_contra! h
      exact hl ⟨(le_max_left ..).trans h.le,(le_max_right ..).trans h.le⟩
    rw [Set.indicator_of_notMem hl, hg, mul_zero, sub_zero, sub_zero]
    change price₁ c (some e) p.2 (winner (some e) p) + price₂ c (some e) p.1 (winner (some e) p)
      - (price₁ c none p.2 (some (soldWinner p)) + price₂ c none p.1 (some (soldWinner p))) = _
    simpa only [winner, if_neg hn] using sold_diff c e p (soldWinner p)

end ShiftedAuction
