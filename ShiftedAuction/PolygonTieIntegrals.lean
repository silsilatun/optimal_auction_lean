import ShiftedAuction.PolygonFieldExtension
import ShiftedAuction.OuterEdges
import Mathlib.Tactic

/-! Both component traces of the losing field are integrable on the
physical tie segment in either orientation, including its endpoints. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Menu

theorem diagonal_mem_closedPolygon {a b x : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (tieStart a b) (tieEnd a b)) : (x,a+b-x) ∈ closedPolygon (a,b) := by
  have hs := (face_intervals ha hb).2.2.1
  have hx₁ : x ≤ faceUpper a := hx.2.trans (min_le_left ..)
  have hx₂ : x ≤ a+b := hx.2.trans (min_le_right ..)
  have ht : a+b-x ≤ tieEnd b a := by
    have h := hx.1
    unfold tieStart at h
    linarith
  exact ⟨⟨hs.trans hx.1,hx₁⟩,⟨sub_nonneg.mpr hx₂,ht.trans (min_le_left ..)⟩,by dsimp; linarith⟩

theorem physical_tie_integrals (w : ℝ → ℝ) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hs : 0 < a+b) (hS : a+b < 2) (hK : a+b ≠ 1)
    (hw : a+b < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (a+b))
    {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) :
    (IntervalIntegrable (fun x => (field w (a,b) (x,a+b-x)).1*φ (x,a+b-x)) volume (tieStart a b) (tieEnd a b) ∧
      IntervalIntegrable (fun x => (field w (a,b) (x,a+b-x)).2*φ (x,a+b-x)) volume (tieStart a b) (tieEnd a b)) ∧
    (IntervalIntegrable (fun y => (field w (a,b) (a+b-y,y)).1*φ (a+b-y,y)) volume (tieStart b a) (tieEnd b a) ∧
      IntervalIntegrable (fun y => (field w (a,b) (a+b-y,y)).2*φ (a+b-y,y)) volume (tieStart b a) (tieEnd b a)) := by
  obtain ⟨P,hP,eP⟩ := regular_field_extension (h:=(a,b)) w ha.1 hb.1 hs hS hK hw
  have hsw : sumValue (b,a)=a+b := by dsimp [sumValue]; ring
  obtain ⟨Q,hQ,eQ⟩ := regular_field_extension (h:=(b,a)) w hb.1 ha.1 (by rwa [hsw]) (by rwa [hsw])
    (by rwa [hsw]) (by rwa [hsw])
  have path {u v : ℝ} (huv : u ≤ v) (f : ℝ → ℝ × ℝ) (hf : Continuous f)
      (hmem : ∀ t ∈ Icc u v, f t ∈ closedPolygon (a,b)) :
      IntervalIntegrable (fun t => (field w (a,b) (f t)).1*φ (f t)) volume u v ∧
      IntervalIntegrable (fun t => (field w (a,b) (f t)).2*φ (f t)) volume u v := by
    have hp := ((hP.continuous.comp hf).mul (hc.comp hf)).intervalIntegrable (μ:=volume) u v
    have hq := ((hQ.continuous.comp (continuous_swap.comp hf)).mul (hc.comp hf)).intervalIntegrable (μ:=volume) u v
    constructor
    · apply hp.congr_uIoo
      rw [uIoo_of_le huv]
      intro t ht
      exact congrArg (fun z => z*φ (f t)) (eP (hmem t ⟨ht.1.le,ht.2.le⟩)).symm
    · apply hq.congr_uIoo
      rw [uIoo_of_le huv]
      intro t ht
      have hq' := hmem t ⟨ht.1.le,ht.2.le⟩
      have hL : sumValue (f t) ≤ a+b := hq'.2.2
      have hR : rho (f t) ≠ 0 := by dsimp [rho]; linarith
      have hs' := field_swap_fst w (a,b) (f t) hR
      have hp' := eQ ((closedPolygon_swap (a,b) (f t).swap).1 hq')
      exact congrArg (fun z => z*φ (f t)) (hp'.symm.trans hs')
  constructor
  · exact path (face_intervals ha hb).2.2.2.1 _ (continuous_id.prodMk (continuous_const.sub continuous_id))
      (fun _ hx => diagonal_mem_closedPolygon ha hb hx)
  · apply path (face_intervals hb ha).2.2.2.1 _ ((continuous_const.sub continuous_id).prodMk continuous_id)
    intro t ht
    have e := diagonal_mem_closedPolygon hb ha ht
    have hq := (closedPolygon_swap (a,b) (t,b+a-t)).2 e
    change (a+b-t,t) ∈ closedPolygon (a,b)
    simpa only [Prod.swap_prod_mk,add_comm b a] using hq

end
end ShiftedAuction.Rows
