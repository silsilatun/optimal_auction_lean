import ShiftedAuction.PhysicalRows
import ShiftedAuction.PolygonCharts
import Mathlib.Tactic

/-! For a fixed upper winner the denominator ρ is at least 2−s on the
loser polygon. Replacing it by max(ρ,2−s) gives continuous extensions of
the two corrected formulas to the whole plane. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField

private def extendedSlope (u v a _b r : ℝ) :=
  outerKappa (a-u)-outerKappa a*topTailDerivative (u+v) u -
  (2*r+6*r^2)*correctionG (u/r) (v/r) (a/r) -
  correctionWeight r*((3/7)*(u/r)*correctionL (u/r) (v/r) (a/r))

private theorem ae_avoid_sum (k : ℝ) : ∀ᵐ q : ℝ × ℝ, q.1+q.2 ≠ k := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (by exact (measurableSet_eq_fun (measurable_fst.add measurable_snd)
    measurable_const).compl)).2
  filter_upwards with x
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (k-x)] with y hy
  intro he
  apply hy
  change x+y=k at he
  linarith

theorem high_polygon_chart (w : ℝ → ℝ) {h : ℝ × ℝ} (hs : 1 < sumValue h) (hS : sumValue h < 2) :
    ChartData h (fun q => (field w h q).1) (physicalRowDensity w h) := by
  classical
  let R (q : ℝ × ℝ) := max (2-sumValue h) (rho q)
  let A (q : ℝ × ℝ) := correctionWeight (R q)*(R q)*
    correctionG ((1-h.1)/R q) ((1-h.2)/R q) ((1-q.1)/R q)
  let B (q : ℝ × ℝ) := (3+extendedSlope (1-h.1) (1-h.2) (1-q.1) (1-q.2) (R q) +
    extendedSlope (1-h.2) (1-h.1) (1-q.2) (1-q.1) (R q))/2
  let K := {q : ℝ × ℝ | rho q < 1/3}
  have hR : Continuous R := by dsimp [R,rho,sumValue]; fun_prop
  have hpos (q : ℝ × ℝ) : R q ≠ 0 := (lt_of_lt_of_le (sub_pos.mpr hS) (le_max_left ..)).ne'
  have hP : Continuous outerProfile := continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_outerProfile x).continuousAt)
  have hκ := slope_continuous
  have hBase : Continuous (topBaseEntry h) := by unfold topBaseEntry; fun_prop
  have hA : Continuous A := by dsimp [A,correctionWeight,correctionG,topQ,topY]; fun_prop (disch := exact hpos _)
  have hB : Continuous B := by dsimp [B,extendedSlope,correctionG,correctionL,correctionWeight,topQ,topY]; fun_prop (disch := exact hpos _)
  have hK : MeasurableSet K := measurableSet_lt (show Measurable (fun q : ℝ × ℝ => rho q) by dsimp [rho,sumValue]; fun_prop) measurable_const
  let F : PieceChart (ℝ × ℝ) := ⟨K,hK,fun q => topBaseEntry h q+A q,topBaseEntry h,hBase.add hA,hBase⟩
  let D : PieceChart (ℝ × ℝ) := ⟨K,hK,B,fun q => 3/2-topBaseSlope h q.1,hB,
    continuous_const.sub ((topBaseSlope_continuous h).comp continuous_fst)⟩
  refine ⟨F,D,?_,?_⟩
  · intro q hq
    have hL : sumValue q ≤ sumValue h := hq.2.2
    have hre : R q = rho q := max_eq_right (by dsimp [rho]; linarith)
    by_cases hc : q ∈ K
    · have hr : rho q < 1/3 := hc
      have hr' : 0 < rho q := by dsimp [rho]; linarith
      change (field w h q).1 = F.eval q
      rw [F.eval_mem hc,field_block_first w hS hr' hr]
      change _ = topBaseEntry h q+A q
      simp only [topBaseEntry,A,hre]
    · change (field w h q).1 = F.eval q
      rw [F.eval_notMem hc]
      exact top_field_first w hs hS (le_of_not_gt hc)
  · filter_upwards [ae_restrict_mem (measurableSet_polygon ..),
      ae_restrict_of_ae (s:=losingPolygon h) (ae_avoid_sum (5/3))] with q hq he
    rcases q with ⟨x,t⟩
    obtain ⟨_,_,_,_,hL⟩ := polygon_mem.mp hq
    have hre : R (x,t) = rho (x,t) := max_eq_right (by dsimp [rho,sumValue]; linarith)
    by_cases hc : (x,t) ∈ K
    · have hr : rho (x,t) < 1/3 := hc
      change physicalRowDensity w h (x,t) = D.eval (x,t)
      rw [D.eval_mem hc,physicalRowDensity,if_pos hr]
      change physicalBlockDeficit w h (x,t)/2 = B (x,t)
      have H := physicalBlockDeficit_eq (u:=1-h.1) (v:=1-h.2) (a:=1-x) (b:=1-t) w
        (by dsimp [sumValue] at hS; linarith) (by dsimp [sumValue] at hS; linarith) (by dsimp [rho,sumValue] at hr; linarith)
      simp only [sub_sub_cancel,Prod.mk.eta] at H
      simp only [H,B,hre,extendedSlope,blockRowSlope,show (1-x)+(1-t) = rho (x,t) by dsimp [rho,sumValue]; ring,
        show (1-t)+(1-x) = rho (x,t) by dsimp [rho,sumValue]; ring]
    · change physicalRowDensity w h (x,t) = D.eval (x,t)
      rw [D.eval_notMem hc]
      have hr : 1/3 ≤ rho (x,t) := le_of_not_gt hc
      exact top_row_density_f1 w hs hS (lt_of_le_of_ne (by dsimp [rho,sumValue] at hr; linarith) he)

end
end ShiftedAuction.Rows
