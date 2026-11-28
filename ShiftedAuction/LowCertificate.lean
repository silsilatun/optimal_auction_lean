module
public import ShiftedAuction.LowField

/-! The component floor on the two low-level regions meeting the exponential
interface and the pure strip. At an interpolation knot the incident cells use
their own one-sided trace. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Filter Topology

theorem low_actual_slack (w : ℝ → ℝ) {s p q dw : ℝ} (hs : 0 < s) (hs' : s < 1/3)
    (hp : p ∈ Icc 0 s) (hq : q ∈ Icc 0 s) (hW : HasDerivAt (activeWeight w) dw s) :
    3*q/2-(field w (p,s-p) (q,s-q)).1 = mixingSlack s p q (activeWeight w s) dw := by
  rw [low_field_first w hs hs' hp hq ⟨by linarith [hq.2],by linarith [hq.1]⟩ hW]
  exact low_first_tie_slack hs.ne' (bandPrimitive_pos_small hs hs'.le).ne' _ _ _ _

theorem exponential_active {s : ℝ} (hs : s < 11/80) :
    activeWeight outerWeight =ᶠ[𝓝 s] interfaceWeight := by
  filter_upwards [gt_mem_nhds hs] with z hz
  rw [activeWeight,ite_eq_left (show z ≤ 1/5 by linarith),outerWeight,ite_eq_left hz]

theorem exponential_component_floor {s p x y : ℝ} (hZ : interfaceLevel ≤ s) (hs' : s < 11/80)
    (hp : p ∈ Icc 0 s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ s) :
    -interfaceInv ≤ (field outerWeight (p,s-p) (x,y)).1 := by
  have hs := interfaceLevel_bounds.1.trans_le hZ
  have hk : s ∉ interiorKnots := by
    simp only [interiorKnots,Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hd := hasDerivAt_interfaceWeight (by linarith : s ≠ 0)
  have hW := hd.congr_of_eventuallyEq (exponential_active hs')
  apply low_component_floor_of_signs hZ (by linarith) hk hp hx hy hl hW
  · intro z hz
    rw [(exponential_active hs').eq_of_nhds,← hd.deriv]
    exact interface_row_density_nonneg hZ hs'.le hp.1 hp.2 (hx.trans hz.1) (by linarith [hz.2])
  · rw [(exponential_active hs').eq_of_nhds,← hd.deriv]
    exact interface_tieSlack_nonneg hZ hs'.le (by linarith [hp.2]) (by linarith [hp.1]) hy (by linarith)

theorem pure_active {s : ℝ} (w : ℝ → ℝ) (hs : 1/5 < s) :
    activeWeight w =ᶠ[𝓝 s] (fun _ => (1:ℝ)) := by
  filter_upwards [lt_mem_nhds hs] with z hz
  exact ite_eq_right hz.not_ge

theorem pure_low_component_floor {s p x y : ℝ} (hs : 1/5 < s) (hs' : s < 1/3)
    (hp : p ∈ Icc 0 s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ s) :
    -interfaceInv ≤ (field outerWeight (p,s-p) (x,y)).1 := by
  have hZ : interfaceLevel ≤ s := by linarith [interfaceLevel_bounds.2]
  have hk : s ∉ interiorKnots := by
    simp only [interiorKnots,Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hh : 0 < s := by linarith
  have hW := (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq (pure_active outerWeight hs)
  apply low_component_floor_of_signs hZ hs' hk hp hx hy hl hW
  · intro z hz
    rw [(pure_active outerWeight hs).eq_of_nhds]
    simp only [one_mul,zero_mul,add_zero]
    linarith only [stripDensity_floor hh hs'.le hp.1 hp.2 (hx.trans hz.1) (by linarith [hz.2] : z ≤ s)]
  · rw [(pure_active outerWeight hs).eq_of_nhds]
    simpa [mixingSlack] using pureStripSlack_nonneg hh hs'.le (by linarith [hp.2] : 0≤s-p)
      (by linarith [hp.1]) hy (by linarith)

end
end
end ShiftedAuction.OuterField
