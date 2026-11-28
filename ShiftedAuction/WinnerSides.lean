import ShiftedAuction.WinnerBands
import ShiftedAuction.WinnerBoundary
import ShiftedAuction.OuterEdges

noncomputable section
namespace ShiftedAuction.Menu
open Set OuterField Boundary

private theorem lower_side_first (w : ℝ → ℝ) (z : Bid) {s : ℝ} (hs : total z < s)
    (h₁ : s ≠ 1) (hk : s < 1+faceLower z.1) :
    (field w (faceLower z.1,s-faceLower z.1) (bidPoint z)).1 = 3*faceLower z.1/2 := by
  have htot : (z.1:ℝ)+(z.2:ℝ) < s := hs
  by_cases ha : (z.1:ℝ) ≤ 1/3
  · have he : faceLower z.1 = 0 := max_eq_left (sub_nonpos.mpr ha)
    rw [he] at hk ⊢
    simp only [sub_zero,mul_zero,zero_div]
    exact winner_left_normal w (by linarith [z.1.property.1,z.2.property.1]) (by linarith)
      _ (by change 1/3 ≤ 2-total z; linarith)
  · let u := faceLower z.1
    have he : u = (z.1:ℝ)-1/3 := max_eq_right (by linarith)
    have heu : u+1/3 = (z.1:ℝ) := by linarith
    have H := winner_first_face (a:=u) w (le_max_left 0 ((z.1:ℝ)-1/3)) z.2.property.1
      (by rw [heu]; exact z.1.property.2) (show s-u ≤ 1 by linarith) (by linarith : u+1/3+(z.2:ℝ) ≤ u+(s-u))
      (by simpa using h₁)
    rw [heu] at H; exact H

private theorem lower_side_second (w : ℝ → ℝ) (z : Bid) {s : ℝ} (hs : total z < s)
    (h₁ : s ≠ 1) (hk : s < 1+faceLower z.2) (ht : s < 2) :
    (field w (s-faceLower z.2,faceLower z.2) (bidPoint z)).2 = 3*faceLower z.2/2 := by
  have he : total z.swap = total z := add_comm _ _
  rw [field_swap w _ _ (show rho (bidPoint z) ≠ 0 from (sub_pos.mpr (hs.trans ht)).ne')]
  simpa only [Prod.swap,bidPoint] using lower_side_first w z.swap (by rwa [he]) h₁ hk

def leftSide (w : ℝ → ℝ) (z : Bid) (s : ℝ) (v : ℝ × ℝ → ℝ) (high : Bool) :=
  if high then lateralValue w z (s-1,1) 1*v (s-1,1)
  else lateralValue w z (faceLower z.1,s-faceLower z.1) 0*v (faceLower z.1,s-faceLower z.1)

def rightSide (w : ℝ → ℝ) (z : Bid) (s : ℝ) (v : ℝ × ℝ → ℝ) (high : Bool) :=
  if high then lateralValue w z (1,s-1) 0*v (1,s-1)
  else lateralValue w z (s-faceLower z.2,faceLower z.2) 1*v (s-faceLower z.2,faceLower z.2)

theorem actual_sides (w : ℝ → ℝ) (z : Bid) (v : ℝ × ℝ → ℝ) {s : ℝ}
    (hs : total z < s) (h₁ : s ≠ 1) (ht : s < 2) (L R : Bool)
    (hL : if L then 1+faceLower z.1 < s else s < 1+faceLower z.1)
    (hR : if R then 1+faceLower z.2 < s else s < 1+faceLower z.2) :
    rightSide w z s v R - leftSide w z s v L = winnerSide z v s := by
  have lf : leftSide w z s v L =
      if s ≤ 1+faceLower z.1 then 3*faceLower z.1/2*v (faceLower z.1,s-faceLower z.1) else -v (s-1,1) := by
    cases L with
    | false => simp only [Bool.false_eq_true,ite_false] at hL
               simp [leftSide,lateralValue,lower_side_first w z hs h₁ hL,hL.le]
    | true =>
      change 1+faceLower z.1 < s at hL
      have H := winner_upper_normal w (show 0 < s-1 by linarith [show 0≤faceLower z.1 from le_max_left ..])
        (show s-1 < 1 by linarith) (bidPoint z) (sub_pos.mpr (hs.trans ht)).ne'
      simp only [leftSide,ite_true,lateralValue,one_mul,sub_add_cancel_left,ite_eq_right hL.not_ge,H,neg_one_mul]
  have rf : rightSide w z s v R =
      if s ≤ 1+faceLower z.2 then -(3*faceLower z.2/2)*v (s-faceLower z.2,faceLower z.2) else v (1,s-1) := by
    cases R with
    | false =>
      change s < 1+faceLower z.2 at hR
      have H := lower_side_second w z hs h₁ hR ht
      simp only [rightSide,Bool.false_eq_true,ite_false,lateralValue,one_mul,ite_eq_left hR.le]
      rw [show ∀ a b : ℝ, a-(a+b) = -b from fun _ _ => by ring,H]
    | true =>
      change 1+faceLower z.2 < s at hR
      have H := winner_right_normal w (show 0 < s-1 by linarith [show 0≤faceLower z.2 from le_max_left ..])
        (show s-1 < 1 by linarith) (bidPoint z)
      simp [rightSide,lateralValue,H,hR.not_ge]
  rw [lf,rf]; rfl

end ShiftedAuction.Menu
