import ShiftedAuction.WinnerSides
import ShiftedAuction.ClippedBalance
import ShiftedAuction.ClippedRepresentative

/-! Split the sweep at the profile change and at the two levels where
a boundary switches between a split-sale face and the edge of the square. -/
noncomputable section
namespace ShiftedAuction.Menu
open Set MeasureTheory OuterField Boundary

private def geometry (z : Bid) (L R : Bool) : AffineBand where
  leftAtZero := if L then -1 else faceLower z.1
  leftSlope := if L then 1 else 0
  rightAtZero := if R then 1 else -faceLower z.2
  rightSlope := if R then 0 else 1

private def branch (k a b : ℝ) (h : Bool) := if h then k ≤ a else b ≤ k

private theorem cut_at {P : ℝ → ℝ → Prop} {k a b : ℝ} (hab : a ≤ b)
    (join : ∀ {x y t}, x ≤ y → y ≤ t → P x y → P y t → P x t)
    (piece : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ∀ h : Bool, branch k x y h → P x y) : P a b := by
  by_cases ha : k ≤ a
  · exact piece a b le_rfl hab le_rfl true ha
  by_cases hb : b ≤ k
  · exact piece a b le_rfl hab le_rfl false hb
  have hx := (lt_of_not_ge ha).le
  have hy := (lt_of_not_ge hb).le
  exact join hx hy (piece _ _ le_rfl hx hy false le_rfl) (piece _ _ hx hy le_rfl true le_rfl)

private theorem geometry_bounds {z : Bid} {s a b : ℝ} {L R : Bool}
    (hs : s ∈ Icc a b) (hL : branch (1+faceLower z.1) a b L) (hR : branch (1+faceLower z.2) a b R) :
    (geometry z L R).left s = winnerLower z s ∧ (geometry z L R).right s = winnerUpper z s := by
  constructor
  · cases L
    · change b ≤ 1+faceLower z.1 at hL
      change faceLower z.1+0*s = max (faceLower z.1) (s-1)
      rw [zero_mul,add_zero,max_eq_left (by linarith [hs.2])]
    · change 1+faceLower z.1 ≤ a at hL
      change -1+1*s = max (faceLower z.1) (s-1)
      rw [max_eq_right (by linarith [hs.1])]; ring
  · cases R
    · change b ≤ 1+faceLower z.2 at hR
      change -faceLower z.2+1*s = min 1 (s-faceLower z.2)
      rw [min_eq_right (by linarith [hs.2])]; ring
    · change 1+faceLower z.2 ≤ a at hR
      change 1+0*s = min 1 (s-faceLower z.2)
      rw [min_eq_left (by linarith [hs.1])]; ring

private theorem strict_width (z : Bid) {s : ℝ} (hs : total z < s) (ht : s < 2) :
    winnerLower z s < winnerUpper z s := by
  have ha := z.1.property
  have hb := z.2.property
  change (z.1:ℝ)+(z.2:ℝ) < s at hs
  unfold winnerLower winnerUpper
  rw [lt_min_iff,max_lt_iff,max_lt_iff,max_lt_iff,max_lt_iff]
  have hB : max 0 ((z.2:ℝ)-1/3) ≤ z.2 := max_le hb.1 (by linarith)
  have hB' : max 0 ((z.2:ℝ)-1/3) < 1 := max_lt (by norm_num) (by linarith [hb.2])
  exact ⟨⟨⟨by norm_num,by linarith [ha.2]⟩,by linarith⟩,
    ⟨⟨by linarith [ha.1],by linarith⟩,by linarith⟩⟩

private theorem geometry_sides (z : Bid) (w : ℝ → ℝ) (v : ℝ × ℝ → ℝ)
    {s a b : ℝ} (hs : s ∈ Ioo a b) (hz : total z ≤ a) (hb : b < 2) (h₁ : s ≠ 1)
    {L R : Bool} (hL : branch (1+faceLower z.1) a b L) (hR : branch (1+faceLower z.2) a b R) :
    let B := geometry z L R
    lateralValue w z (B.point (s,1)) (B.speed 1)*v (B.point (s,1))-
      lateralValue w z (B.point (s,0)) (B.speed 0)*v (B.point (s,0)) = winnerSide z v s := by
  have hl : if L then 1+faceLower z.1 < s else s < 1+faceLower z.1 := by
    cases L
    · exact hs.2.trans_le hL
    · exact lt_of_le_of_lt hL hs.1
  have hr : if R then 1+faceLower z.2 < s else s < 1+faceLower z.2 := by
    cases R
    · exact hs.2.trans_le hR
    · exact lt_of_le_of_lt hR hs.1
  have h := actual_sides w z v (hz.trans_lt hs.1) h₁ (hs.2.trans hb) L R hl hr
  cases L <;> cases R <;>
    simpa [geometry,AffineBand.point,AffineBand.speed,AffineBand.left,AffineBand.right,cellPoint,
      leftSide,rightSide,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using h

theorem regular_truncated_winner (z : Bid) (w : ℝ → ℝ) {v : ℝ × ℝ → ℝ} (hv : LipschitzWith 2 v)
    {a b : ℝ} (h₀ : 1/3 ≤ total z) (hz : total z ≤ a) (hab : a ≤ b) (hb : b < 2) :
    WinnerBalance z w v a b := by
  apply cut_at (k:=1) hab WinnerBalance.join
  intro x y hx hxy hy T hT
  have rep : ∃ A, LocallyC11 A ∧ ∀ q : ℝ × ℝ, sumValue q ∈ Icc x y → stream w q (bidPoint z) = A q := by
    cases T
    · change y ≤ 1 at hT
      have hρ : 1/3 ≤ rho (bidPoint z) := by change 1/3 ≤ 2-total z; linarith
      obtain ⟨A,reg,hA⟩ := strip_representative w _ hρ
      exact ⟨A,reg,fun q hq => hA q ⟨h₀.trans (hz.trans (hx.trans hq.1)),hq.2.trans hT⟩⟩
    · change 1 ≤ x at hT
      obtain ⟨A,reg,hA⟩ := top_representative w (bidPoint z) (hy.trans_lt hb)
      exact ⟨A,reg,fun q hq => hA q ⟨hT.trans hq.1,hq.2⟩⟩
  obtain ⟨A,reg,hA⟩ := rep
  apply cut_at (k:=1+faceLower z.1) hxy WinnerBalance.join
  intro m n hm hmn hn L hL
  apply cut_at (k:=1+faceLower z.2) hmn WinnerBalance.join
  intro c d hc hcd hd R hR
  have hL' : branch (1+faceLower z.1) c d L := by
    cases L
    · exact hd.trans hL
    · exact le_trans hL hc
  have lo := hx.trans (hm.trans hc)
  have hi := hd.trans (hn.trans hy)
  have H := fun s (hs : s ∈ Icc c d) => geometry_bounds hs hL' hR
  apply winner_piece_balance hcd (hi.trans_lt hb) (hz.trans lo) (by linarith) (geometry z L R) H _
    reg hv (fun q hq => hA q ⟨hm.trans (hc.trans hq.1),hq.2.trans (hd.trans hn)⟩)
  · intro s hs
    have h₁ : s ≠ 1 := by
      cases T
      · change y ≤ 1 at hT; exact (hs.2.trans_le (hd.trans (hn.trans hT))).ne
      · change 1 ≤ x at hT; exact (lt_of_le_of_lt (hT.trans (hm.trans hc)) hs.1).ne'
    exact geometry_sides z w v hs (hz.trans lo) (hi.trans_lt hb) h₁ hL' hR
  · intro s hs
    obtain ⟨he,hf⟩ := H s ⟨hs.1.le,hs.2⟩
    rw [he,hf]
    exact strict_width _ ((hz.trans lo).trans_lt hs.1) (hs.2.trans_lt (hi.trans_lt hb))

end ShiftedAuction.Menu
