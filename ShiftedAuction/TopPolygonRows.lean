import ShiftedAuction.PhysicalRows
import ShiftedAuction.BlockRowEdge
import Mathlib.Tactic

/-! For each winner above level 5/3 the horizontal physical density changes
formula at x=5/3−t. The integrated row margin is positive on both sides. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Filter Topology

private theorem block_integrable (w : ℝ → ℝ) (h : ℝ × ℝ) {t b r : ℝ}
    (hs : sumValue h < 2) (he : b+t = 5/3) (hbr : b ≤ r) (hr : r+t ≤ sumValue h) :
    IntervalIntegrable (fun x => physicalRowDensity w h (x,t)) volume b r := by
  let F : ℝ → ℝ := fun x => (3 + blockRowSlope (1-h.1) (1-h.2) (1-x) (1-t) +
    blockRowSlope (1-h.2) (1-h.1) (1-t) (1-x))/2
  have hi : ContinuousOn F (Icc b r) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hR : (1-x)+(1-t) ≠ 0 := by linarith [hx.2]
    have hR' : (1-t)+(1-x) ≠ 0 := by linarith [hx.2]
    have hk := slope_continuous
    dsimp [F,blockRowSlope,correctionWeight,correctionG,correctionL,topQ,topY]
    fun_prop (disch := first | assumption | positivity)
  apply (hi.intervalIntegrable_of_Icc hbr).congr_uIoo
  rw [uIoo_of_le hbr]
  intro x hx
  change F x = physicalRowDensity w h (x,t)
  have hR : rho (x,t) < 1/3 := by dsimp [rho,sumValue]; linarith [hx.1]
  rw [physicalRowDensity,if_pos hR]
  have H := physicalBlockDeficit_eq (u:=1-h.1) (v:=1-h.2) (a:=1-x) (b:=1-t) w
    (by dsimp [sumValue] at hs; linarith) (by linarith [hx.2]) (by linarith [hx.1])
  simp only [sub_sub_cancel,Prod.mk.eta] at H
  change _ = physicalBlockDeficit w h (x,t)/2
  rw [H]

theorem top_physical_edge (w : ℝ → ℝ) {h : ℝ × ℝ} {t : ℝ}
    (h₁ : h.1 ≤ 1) (h₂ : h.2 ≤ 1) (hs : 5/3 ≤ sumValue h) (hS : sumValue h < 2) :
    0 ≤ (physicalRows w h).edge t := by
  change 0 ≤ edgeCharge h.1 (sumValue h) t (fun x => (field w h (x,t)).1)
  rw [edgeCharge]
  split_ifs with hedge
  · apply sub_nonneg.mpr
    by_cases hR : rho (1,t) < 1/3
    · exact field_right_in_block w h₁ h₂ hS (by linarith [hedge.2]) hR
    · have hr : 1/3 ≤ 1-t := by dsimp [rho,sumValue] at hR; linarith
      have H := top_winner_edge_outside (r:=1-t) (s:=2-sumValue h) (x:=1-h.1) w
        (by linarith) (by linarith) (by linarith) (by dsimp [sumValue]; linarith) hr
      simpa only [sub_sub_cancel,show 1-(2-sumValue h-(1-h.1))=h.2 by dsimp [sumValue]; ring,
        Prod.mk.eta] using H
  · exact le_rfl

/-- All one-dimensional conditions of the row inequality hold for every
height t. The only point omitted from the density sign is the cut itself,
which has Lebesgue measure zero. -/
theorem top_physical_row (w : ℝ → ℝ) {h : ℝ × ℝ} {t : ℝ}
    (h₁ : h.1 ≤ 1) (h₂ : h.2 ≤ 1) (hs : 5/3 ≤ sumValue h) (hS : sumValue h < 2)
    (ht : t ∈ Icc (0:ℝ) 1) :
    let R := physicalRows w h
    0 ≤ R.stop t ∧ 0 ≤ R.edge t ∧ 0 ≤ R.mass t ∧
      IntervalIntegrable (R.density t) volume 0 (R.stop t) ∧
      0 ≤ᵐ[volume.restrict (Ioc 0 (R.stop t))] R.density t := by
  let r := min 1 (sumValue h-t)
  let b := 5/3-t
  have hside : 1 ≤ h.1+1/3 := by dsimp [sumValue] at hs; linarith
  have he : (physicalRows w h).stop t = r := by
    change min (min 1 (h.1+1/3)) (sumValue h-t) = r
    rw [min_eq_left hside]
  have hed := top_physical_edge (t:=t) w h₁ h₂ hs hS
  have hpos : 0 ≤ r := le_min zero_le_one (by linarith [ht.2])
  have hr₁ : r ≤ 1 := min_le_left .. 
  have hrL : r+t ≤ sumValue h := by dsimp [r]; linarith only [min_le_right 1 (sumValue h-t)]
  have hs' : 1 < sumValue h := by linarith
  have hsign : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 r)] (fun x => physicalRowDensity w h (x,t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (s:=Ioc 0 r) (Measure.ae_ne (volume : Measure ℝ) b)] with x hx hx'
    exact top_row_density_nonneg w h₁ h₂ (hx.2.trans hr₁) ht.2 hs' hS
      (by linarith [hx.2]) (by intro he; apply hx'; dsimp [b]; linarith)
  change _ ∧ _ ∧ 0 ≤ rowMass ((physicalRows w h).stop t) ((field w h (0,t)).1)
    ((physicalRows w h).edge t) (fun x => physicalRowDensity w h (x,t)) ∧ _ ∧ _
  rw [he]
  refine ⟨hpos,hed,?_,?_,hsign⟩
  all_goals by_cases hcut : r ≤ b
  · have H := top_preblock_integral w hs' hS hpos (show r+t ≤ 5/3 by dsimp [b] at hcut; linarith)
    rcases le_total 1 (sumValue h-t) with hh | hh
    · have hright : r = 1 := min_eq_left hh
      have hedge : (physicalRows w h).edge t = (field w h (1,t)).1-1 := by
        change edgeCharge h.1 (sumValue h) t (fun x => (field w h (x,t)).1) = _
        rw [edgeCharge,if_pos ⟨hside,hh⟩]
      unfold rowMass
      rw [H.2,hright,hedge]
      linarith
    · have hright : r = sumValue h-t := min_eq_right hh
      have heq : r+t = 5/3 := by dsimp [b] at hcut; linarith
      have hentry := field_top_entry (x:=h.1) (y:=h.2) (a:=r) (b:=t) w h₁ h₂ hr₁ ht.2 hs hS heq
      unfold rowMass
      rw [H.2]
      linarith
  · have hb : 0 ≤ b := by dsimp [b]; linarith [ht.2]
    have hb' := (lt_of_not_ge hcut).le
    have hi := top_preblock_integral w hs' hS hb (show b+t ≤ 5/3 by dsimp [b]; linarith)
    have hj := block_integrable w h hS (show b+t=5/3 by dsimp [b]; ring) hb' hrL
    have hN : 0 ≤ ∫ x in b..r, physicalRowDensity w h (x,t) := by
      rw [intervalIntegral.integral_of_le hb']
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact top_row_density_nonneg w h₁ h₂ (hx.2.trans hr₁) ht.2 hs' hS (by linarith [hx.2])
        (by dsimp [b] at hx; linarith [hx.1])
    have hentry := field_top_entry (x:=h.1) (y:=h.2) (a:=b) (b:=t) w h₁ h₂
      (hb'.trans hr₁) ht.2 hs hS (by dsimp [b]; ring)
    unfold rowMass
    rw [← intervalIntegral.integral_add_adjacent_intervals hi.1 hj,hi.2]
    linarith
  · exact (top_preblock_integral w hs' hS hpos (by dsimp [b] at hcut; linarith)).1
  · have hb : 0 ≤ b := by dsimp [b]; linarith [ht.2]
    exact ((top_preblock_integral w hs' hS hb (by dsimp [b]; linarith)).1).trans
      (block_integrable w h hS (by dsimp [b]; ring) (lt_of_not_ge hcut).le hrL)

end
end ShiftedAuction.Rows
