module
public import ShiftedAuction.BlockRowPolynomial
public import ShiftedAuction.TopRows
public import ShiftedAuction.BlockRowField
import Mathlib.Tactic

/-! Right-edge trace for arbitrary winners inside the corrected top block. -/

namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open Set Filter Topology OuterField

/-- A right-edge loser lies at (1,1−r). A winner with complementary
coordinates x,s−x lies at (1−x,1−(s−x)). This includes x=0 and s=r. -/
theorem block_edge_actual (w : ℝ → ℝ) {r s x : ℝ}
    (hs : 0 < s) (hx : 0 ≤ x) (hxs : x ≤ s) (hsr : s ≤ r) (hr : r < 1/3) :
    1 ≤ (field w (1-x,1-(s-x)) (1,1-r)).1 := by
  have hR : rho (1,1-r) = r := by unfold rho sumValue; dsimp; ring
  have hS : sumValue (1-x,1-(s-x)) = 2-s := by unfold sumValue; dsimp; ring
  have hr' := hs.trans_le hsr
  have hF := field_block_first (h:=(1-x,1-(s-x))) (l:=(1,1-r)) w
    (hS.trans_lt (by linarith)) (by rw [hR]; exact hr') (by rw [hR]; exact hr)
  rw [hS,hR] at hF
  dsimp only [Prod.fst,Prod.snd] at hF
  simp only [show 1-x-1 = -x by ring,show 1-(s-x)-(1-r)=r-(s-x) by ring,
    show 2-(2-s)=s by ring,sub_sub_cancel,sub_self,zero_div] at hF
  have hband {u : ℝ} (h : u ∈ Icc (-(1/3:ℝ)) (1/3)) := outer_on_band h.1 h.2
  have h₁ := hband (u:=-x) ⟨by linarith,by linarith⟩
  have h₂ := hband (u:=r-(s-x)) ⟨by linarith,by linarith⟩
  have h₃ := hband (u:=s) ⟨by linarith,by linarith⟩
  have h₄ := hband (u:=s-x) ⟨by linarith,by linarith⟩
  have h₅ := hband (u:=x) ⟨by linarith,by linarith⟩
  have h₆ := hband (u:=r) ⟨by linarith,by linarith⟩
  have hc : r*correctionG (x/r) ((s-x)/r) 0 = x*(33/14 - 6/7*(x/r)) := by
    unfold correctionG topQ topY
    field_simp [hr'.ne']
    <;> ring
  have he : (field w (1-x,1-(s-x)) (1,1-r)).1 - 1 = blockRight r s x := by
    rw [hF,mul_assoc (correctionWeight r) r _,hc]
    simp only [topTailDerivative,tail,blockRight,topBeta,topBracket,correctionWeight,
      h₁.1,h₂.2.2,h₃.1,h₃.2.1,h₄.1,h₄.2.1,h₅.2.1,h₆.1,
      show outerProfile 0 = 1/4 by norm_num [outerProfile,bandProfile]]
    ring
  linarith only [he,blockRight_nonneg hs hx hxs hsr hr.le]

theorem field_right_in_block (w : ℝ → ℝ) {h : ℝ × ℝ} {t : ℝ}
    (hx : h.1 ≤ 1) (hy : h.2 ≤ 1) (hs : sumValue h < 2)
    (hlose : 1+t ≤ sumValue h) (hr : rho (1,t) < 1/3) :
    1 ≤ (field w h (1,t)).1 := by
  rcases h with ⟨x,y⟩
  change x+y < 2 at hs
  change 1+t ≤ x+y at hlose
  change 2-(1+t) < 1/3 at hr
  change x ≤ 1 at hx
  change y ≤ 1 at hy
  have H := block_edge_actual w (r:=1-t) (s:=2-(x+y)) (x:=1-x)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  simpa only [sub_sub_cancel,show 1-(2-(x+y)-(1-x))=y by ring] using H

theorem field_top_in_block (w : ℝ → ℝ) {h : ℝ × ℝ} {t : ℝ}
    (hx : h.1 ≤ 1) (hy : h.2 ≤ 1) (hs : sumValue h < 2)
    (hlose : t+1 ≤ sumValue h) (hr : rho (t,1) < 1/3) :
    1 ≤ (field w h (t,1)).2 := by
  have hρ : rho (1,t) = rho (t,1) := by unfold rho sumValue; dsimp; ring
  have hswap : sumValue h.swap = sumValue h := by dsimp [sumValue]; ring
  have hpos : rho (t,1) ≠ 0 := by dsimp [rho,sumValue]; linarith
  rw [← field_swap_fst w h (t,1) hpos]
  exact field_right_in_block w hy hx (hswap.trans_lt hs)
    (by rw [hswap,add_comm]; exact hlose) (hρ.trans_lt hr)

/-- For the same top winner, the part of the right edge outside the block is
controlled by its entry value. Along this part the profile is zero and its
slope at r−(s−x) is monotone. This also covers the level r=1/3 itself. -/
theorem top_winner_edge_outside (w : ℝ → ℝ) {r s x : ℝ} (hs : 0 < s) (hS : s ≤ 1/3)
    (hx : 0 ≤ x) (hxs : x ≤ s) (hr : 1/3 ≤ r) :
    1 ≤ (field w (1-x,1-(s-x)) (1,1-r)).1 := by
  have hR : rho (1,1-r) = r := by dsimp [rho,sumValue]; ring
  have hsum : sumValue (1-x,1-(s-x)) = 2-s := by dsimp [sumValue]; ring
  have hF := top_field_first (h:=(1-x,1-(s-x))) (l:=(1,1-r)) w
    (by rw [hsum]; linarith) (by rw [hsum]; linarith) (by rw [hR]; exact hr)
  dsimp only [Prod.fst,Prod.snd] at hF
  rw [hsum] at hF
  simp only [sub_sub_cancel,sub_self,show 1-x-1 = -x by ring,
    show 1-(s-x)-(1-r)=r-(s-x) by ring,profile_zero_on_plateau hr,zero_mul,add_zero,
    show outerProfile 0 = 1/4 by norm_num [outerProfile,bandProfile]] at hF
  have hP := outer_on_band (v:=-x) (by linarith) (by linarith)
  have hX := outer_on_band (v:=x) (by linarith) (by linarith)
  have hB := outer_on_band (v:=s) (by linarith) hS
  have hK := outer_on_band (v:=1/3-(s-x)) (by linarith) (by linarith)
  have hBr : topTailDerivative s x = topBracket s x := by
    simp only [topTailDerivative,tail,topBracket,hX.2.1,hB.1,hB.2.1]
  have hmono := profileSlope_mono (show 1/3-(s-x) ∈ Ici 0 by change 0 ≤ _;linarith)
    (show r-(s-x) ∈ Ici 0 by change 0 ≤ _;linarith) (by linarith)
  rw [hK.2.2] at hmono
  have hentry := blockRight_nonneg (r:=1/3) hs hx hxs hS le_rfl
  norm_num only [blockRight,show bandProfile (1/3) = 0 by norm_num [bandProfile],
    zero_mul,add_zero,show (1:ℝ)-3*(1/3)=0 by norm_num] at hentry
  rw [hF,hBr,hP.1]
  linarith only [hentry,mul_le_mul_of_nonneg_left hmono hx]

end
end
end ShiftedAuction.Rows
