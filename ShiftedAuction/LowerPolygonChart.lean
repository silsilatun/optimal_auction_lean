import ShiftedAuction.PhysicalRows
import ShiftedAuction.PolygonCharts
import ShiftedAuction.LowRows
import Mathlib.Tactic

/-! Compact representatives of the field and the row density on the two
lower strip families. One vertical line of density values is immaterial. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Filter Topology

theorem low_polygon_chart (w : ℝ → ℝ) {s p dw : ℝ}
    (hs : 0 < s) (hS : s < 1/3) (hp : p ∈ Icc 0 s) (hw : HasDerivAt (activeWeight w) dw s) :
    ChartData (p,s-p) (fun q => (field w (p,s-p) q).1) (physicalRowDensity w (p,s-p)) := by
  let a := activeWeight w s
  let F (q : ℝ × ℝ) := lowFirst s p q.1 q.2 a dw
  let D (q : ℝ × ℝ) := 3/2+a*stripDensity s p q.1+dw*stripWeightDerivative s p q.1
  have hF : Continuous F := by
    dsimp [F,lowFirst,blendLevel,blendPosition,lowLevel,lowPosition,stripMember,
      bandProfile,bandSlopeMagnitude,bandTail]
    simp only [div_eq_mul_inv]
    fun_prop
  have hD : Continuous D := (continuous_lowRowDensity s p a dw).comp continuous_fst
  refine ⟨PieceChart.one F hF,PieceChart.one D hD,?_,?_⟩
  · intro q hq
    obtain ⟨hq₁,hq₂,hqS⟩ := hq
    change q.1+q.2 ≤ p+(s-p) at hqS
    rw [add_sub_cancel] at hqS
    rw [PieceChart.eval_one]
    exact low_field_first w hs hS hp ⟨hq₁.1,by linarith [hq₂.1]⟩ ⟨hq₂.1,by linarith [hq₁.1]⟩ hw
  · filter_upwards [ae_restrict_mem (measurableSet_polygon ..)] with q hq
    rcases q with ⟨x,t⟩
    obtain ⟨hx,_,ht,_,hL⟩ := polygon_mem.mp hq
    change x+t ≤ p+(s-p) at hL
    rw [add_sub_cancel] at hL
    have hnear : (fun u => (field w (p,s-p) (u,t)).1) =ᶠ[𝓝 x] (fun u => F (u,t)) := by
      filter_upwards [lt_mem_nhds hx,gt_mem_nhds (show x<s by linarith)] with u hu hU
      exact low_field_first w hs hS hp ⟨hu.le,hU.le⟩ ⟨ht.le,by linarith⟩ hw
    have hd : HasDerivAt (fun u => F (u,t)) (-(a*stripDensity s p x+dw*stripWeightDerivative s p x)) x :=
      ((((hasDerivAt_blendLevel_loser (bandPrimitive_pos_small hs hS.le).ne' p x a dw).const_sub
        (3*p/2-1/2)).add_const (blendLevel s (s-p) t a dw)).add_const (blendPosition s (s-p) t a))
    rw [PieceChart.eval_one,physicalRowDensity,if_neg (by dsimp [rho,sumValue]; linarith)]
    rw [(hd.congr_of_eventuallyEq hnear).deriv]
    dsimp [D]; ring

private theorem ae_avoid_fst (k : ℝ) : ∀ᵐ q : ℝ × ℝ, q.1 ≠ k := by
  rw [Measure.volume_eq_prod]
  exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := volume)).tendsto_ae
    (Measure.ae_ne (volume : Measure ℝ) k)

theorem middle_polygon_chart (w : ℝ → ℝ) {s p : ℝ} (hs : 1/3 ≤ s) (hS : s < 1) :
    ChartData (p,s-p) (fun q => (field w (p,s-p) q).1) (physicalRowDensity w (p,s-p)) := by
  classical
  let h : ℝ × ℝ := (p,s-p)
  have hsum : sumValue h = s := by simp [h,sumValue]
  let F (q : ℝ × ℝ) := 3*p/2-1/2 - stripLevelDerivative s p q.1 +
    stripLevelDerivative s (s-p) q.2 + stripPositionDerivative s (s-p) q.2
  let d (x z : ℝ) := 3/2 + (outerKappa (p-x)+z*tail s (s-p) -
    outerKappa (s-x)*outerProfile (s-p)/outerPrimitive s-outerKappa x*tail s p)
  have hk := slope_continuous
  have hP : Continuous outerProfile := continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_outerProfile x).continuousAt)
  have hF : Continuous F := by dsimp [F,stripLevelDerivative,stripPositionDerivative]; fun_prop
  let K := {q : ℝ × ℝ | s-q.1 ≤ 1/3}
  let D : PieceChart (ℝ × ℝ) := ⟨K,measurableSet_le (measurable_const.sub measurable_fst) measurable_const,
    fun q => d q.1 (bandSecond (s-q.1)),fun q => d q.1 0,
    by dsimp [d,bandSecond]; fun_prop,by dsimp [d]; fun_prop⟩
  have hf (x t : ℝ) (hr : x+t ≤ 5/3) : (field w h (x,t)).1=F (x,t) := by
    rw [middle_field_first w (by rwa [hsum]) (by rwa [hsum]) (by dsimp [rho,sumValue]; linarith),hsum]
  refine ⟨PieceChart.one F hF,D,?_,?_⟩
  · intro q hq
    rw [PieceChart.eval_one]
    obtain ⟨_,_,hq⟩ := hq
    rcases q with ⟨x,t⟩
    change x+t ≤ p+(s-p) at hq
    exact hf x t (by linarith)
  · filter_upwards [ae_restrict_mem (measurableSet_polygon ..),
      ae_restrict_of_ae (s:=losingPolygon h) (ae_avoid_fst (s-1/3))] with q hq hne
    rcases q with ⟨x,t⟩
    obtain ⟨_,_,ht,_,hL⟩ := polygon_mem.mp hq
    change x+t ≤ p+(s-p) at hL
    have hn : s-x ≠ 1/3 := by intro he; apply hne; change x=s-1/3; linarith
    have hnear : (fun v => (field w h (v,t)).1) =ᶠ[𝓝 x] (fun v => F (v,t)) := by
      filter_upwards [gt_mem_nhds (show x < 5/3-t by linarith)] with v hv
      exact hf v t (by linarith)
    have H : HasDerivAt (fun v => F (v,t)) (-middleMixed s p x) x :=
      ((((derivative_row (p:=p) (show x ≤ s by linarith) hn).const_sub (3*p/2-1/2)).add_const
        (stripLevelDerivative s (s-p) t)).add_const (stripPositionDerivative s (s-p) t))
    change physicalRowDensity w h (x,t) = D.eval (x,t)
    rw [physicalRowDensity,if_neg (by dsimp [rho,sumValue]; linarith),(H.congr_of_eventuallyEq hnear).deriv,
      sub_neg_eq_add]
    by_cases hx : s-x ≤ 1/3
    · rw [D.eval_mem (show (x,t) ∈ K from hx)]
      simp only [D,middleMixed,profileSecond,ite_eq_left hx,d]
    · rw [D.eval_notMem (show (x,t) ∉ K from hx)]
      simp only [D,middleMixed,profileSecond,ite_eq_right hx,d]

end
end ShiftedAuction.Rows
