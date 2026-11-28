import ShiftedAuction.PolygonFieldExtension
import ShiftedAuction.PolygonGreen
import Mathlib.Tactic

/-! The four sides of the clipping rectangle and the diagonal have zero
area. In the interior, any continuation of a physical field has the same
two coordinate derivatives as the actual representative. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory Filter Topology

theorem ae_mem_interior_closedPolygon (h : ℝ × ℝ) :
    ∀ᵐ q ∂volume.restrict (losingPolygon h), closedPolygon h ∈ 𝓝 q := by
  let a := min 1 (h.1+1/3)
  let b := min 1 (h.2+1/3)
  let s := h.1+h.2
  have hface : ∀ᵐ q : ℝ × ℝ, q.1 ≠ a ∧ q.2 ≠ b ∧ q.1+q.2 ≠ s := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae (p:=fun q : ℝ × ℝ => q.1 ≠ a ∧ q.2 ≠ b ∧ q.1+q.2 ≠ s)
      ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
          (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl))).2
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) a] with x hx
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) b,Measure.ae_ne (volume : Measure ℝ) (s-x)]
      with y hy hk
    exact ⟨hx,hy,fun he => hk (by change x+y=s at he; linarith)⟩
  filter_upwards [ae_restrict_mem (measurableSet_polygon ..),ae_restrict_of_ae hface] with q hq hf
  obtain ⟨hx,hx',ht,ht',hL⟩ := (polygon_mem (x:=q.1) (t:=q.2)).mp hq
  have hX : (Ioo 0 a) ∈ 𝓝 q.1 := Ioo_mem_nhds hx (lt_of_le_of_ne hx' hf.1)
  have hT : (Ioo 0 b) ∈ 𝓝 q.2 := Ioo_mem_nhds ht (lt_of_le_of_ne ht' hf.2.1)
  have hsum : Iio s ∈ 𝓝 (q.1+q.2) := Iio_mem_nhds (lt_of_le_of_ne hL hf.2.2)
  filter_upwards [continuous_fst.continuousAt (x:=q) hX,continuous_snd.continuousAt (x:=q) hT,
    (continuous_fst.add continuous_snd).continuousAt (x:=q) hsum] with v hv₁ hv₂ hvs
  exact ⟨⟨hv₁.1.le,hv₁.2.le⟩,⟨hv₂.1.le,hv₂.2.le⟩,le_of_lt hvs⟩

theorem closedPolygon_derivatives {h : ℝ × ℝ} {F P : ℝ × ℝ → ℝ}
    (he : EqOn F P (closedPolygon h)) :
    ∀ᵐ q ∂volume.restrict (losingPolygon h), F q=P q ∧ dX F q=dX P q ∧ dY F q=dY P q := by
  filter_upwards [ae_mem_interior_closedPolygon h] with q hq
  have hnear : F =ᶠ[𝓝 q] P := Filter.mem_of_superset hq (fun _ hx => he hx)
  have nearx : Tendsto (fun t : ℝ => (t,q.2)) (𝓝 q.1) (𝓝 q) := by
    exact (continuous_id.prodMk (continuous_const (y:=q.2))).continuousAt
  have neary : Tendsto (fun t : ℝ => (q.1,t)) (𝓝 q.2) (𝓝 q) := by
    exact ((continuous_const (y:=q.1)).prodMk continuous_id).continuousAt
  exact ⟨hnear.eq_of_nhds,(hnear.comp_tendsto nearx).deriv_eq,(hnear.comp_tendsto neary).deriv_eq⟩

end
end ShiftedAuction.Rows
