import ShiftedAuction.LinearFloor
import ShiftedAuction.LowRowMass

/-! Signs of both the tie slack and the row deficit, for the two actual
choices of the mixing weight and every regular low winner level. -/
namespace ShiftedAuction.OuterField
noncomputable section
open Set Filter Topology

theorem low_pure_signs {s : ℝ} (hs : 0<s) (hs' : s≤1/3) : LowSigns s 1 0 := by
  constructor
  · intro p x hp hx
    simp only [one_mul,zero_mul,add_zero]
    linarith only [stripDensity_floor hs hs' hp.1 hp.2 hx.1 hx.2]
  · intro p q hp hq
    simpa [mixingSlack] using pureStripSlack_nonneg hs hs' hp.1 hp.2 hq.1 hq.2

theorem low_radial_signs {s : ℝ} (hs : 0<s) (hs' : s≤1/8) : LowSigns s 0 0 := by
  constructor
  · intro p x hp hx; norm_num
  · intro p q hp hq
    simp only [mixingSlack,sub_zero,one_mul,zero_mul,zero_add,add_zero]
    unfold radialSlack
    have hR : 0 ≤ 1/s^2-3/2 := by
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ s+1/8 by linarith)]
    exact add_nonneg (mul_nonneg hp.1 hR) (div_nonneg (mul_nonneg (by norm_num) hq.1) (by norm_num))

private theorem low_piece_signs {piece : TransitionPiece} (hpiece : piece ∈ transitionPieces)
    {s : ℝ} (hlo : piece.lower ≤ s) (hhi : s ≤ piece.upper) :
    LowSigns s (piece.weight s) piece.slope := by
  have hb : 1/8 ≤ piece.lower ∧ piece.upper ≤ 1/5 ∧ 0 ≤ piece.slope := by
    simp only [transitionPieces,List.mem_cons,List.not_mem_nil,or_false] at hpiece
    rcases hpiece with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hw := tableWeight_bounds s
  rw [← piece_weight_eq_table hpiece hlo hhi] at hw
  exact ⟨fun _ _ hp hx => strip_row_density_nonneg (hb.1.trans hlo) (hhi.trans hb.2.1)
    hp.1 hp.2 hx.1 hx.2 hw.1 hw.2 hb.2.2,
    fun _ _ hp hq => table_tieSlack_nonneg hpiece hlo hhi hp.1 hp.2 hq.1 hq.2⟩

private theorem table_piece_active {piece : TransitionPiece} (hpiece : piece ∈ transitionPieces)
    {s : ℝ} (hlo : piece.lower<s) (hhi : s<piece.upper) :
    activeWeight tableWeight =ᶠ[𝓝 s] piece.weight := by
  have hU : piece.upper ≤ 1/5 := by
    simp only [transitionPieces,List.mem_cons,List.not_mem_nil,or_false] at hpiece
    rcases hpiece with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  filter_upwards [lt_mem_nhds hlo,gt_mem_nhds hhi] with y hL hR
  rw [activeWeight,ite_eq_left (hR.le.trans hU),piece_weight_eq_table hpiece hL.le hR.le]

theorem must_sell_low_signs {s : ℝ} (hs : 0<s) (hs' : s<1/3) (hK : s∉interiorKnots) :
    ∃ dw, HasDerivAt (activeWeight tableWeight) dw s ∧ LowSigns s (activeWeight tableWeight s) dw := by
  have hk₁ : s ≠ 1/8 := fun he => hK (by rw [he]; simp [interiorKnots])
  have hk₂ : s ≠ 11/80 := fun he => hK (by rw [he]; simp [interiorKnots])
  have hk₃ : s ≠ 1/5 := fun he => hK (by rw [he]; simp [interiorKnots])
  rcases lt_or_gt_of_ne hk₁ with hlo | hlo
  · have he : activeWeight tableWeight =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds hlo] with y hy
      rw [activeWeight,ite_eq_left (show y≤1/5 by linarith),tableWeight,ite_eq_left hy.le]
    refine ⟨0,(hasDerivAt_const _ _).congr_of_eventuallyEq he,?_⟩
    rw [he.eq_of_nhds]
    exact low_radial_signs hs hlo.le
  rcases lt_or_gt_of_ne hk₃ with hhi | hhi
  · have hpiece : ∃ piece ∈ transitionPieces, piece.lower < s ∧ s < piece.upper := by
      rcases lt_or_gt_of_ne hk₂ with h | h
      · exact ⟨⟨1/8,11/80,0,257/10⟩,by simp [transitionPieces],hlo,h⟩
      · exact inside_table h hhi hK
    obtain ⟨piece,hp,hL,hR⟩ := hpiece
    have he := table_piece_active hp hL hR
    have hd : HasDerivAt piece.weight piece.slope s := by
      convert (((hasDerivAt_id s).sub_const piece.lower).const_mul piece.slope).const_add piece.initial using 1
      · rfl
      · ring
    refine ⟨piece.slope,hd.congr_of_eventuallyEq he,?_⟩
    rw [he.eq_of_nhds]
    exact low_piece_signs hp hL.le hR.le
  · have he := pure_active tableWeight hhi
    refine ⟨0,(hasDerivAt_const _ _).congr_of_eventuallyEq he,?_⟩
    rw [he.eq_of_nhds]
    exact low_pure_signs hs hs'.le

theorem finite_low_signs {s : ℝ} (hZ : interfaceLevel ≤ s) (hs' : s<1/3) (hK : s∉interiorKnots) :
    ∃ dw, HasDerivAt (activeWeight outerWeight) dw s ∧ LowSigns s (activeWeight outerWeight s) dw := by
  have hs : 0<s := by linarith [interfaceLevel_bounds.1]
  have hk : s ≠ 11/80 := fun he => hK (by rw [he]; simp [interiorKnots])
  rcases lt_or_gt_of_ne hk with h | h
  · have he := exponential_active h
    have hW : HasDerivAt interfaceWeight (deriv interfaceWeight s) s :=
      (hasDerivAt_interfaceWeight hs.ne').differentiableAt.hasDerivAt
    refine ⟨_,hW.congr_of_eventuallyEq he,?_⟩
    rw [he.eq_of_nhds]
    exact ⟨fun _ _ hp hx => interface_row_density_nonneg hZ h.le hp.1 hp.2 hx.1 hx.2,
      fun _ _ hp hq => interface_tieSlack_nonneg hZ h.le hp.1 hp.2 hq.1 hq.2⟩
  · have he : activeWeight outerWeight =ᶠ[𝓝 s] activeWeight tableWeight := by
      filter_upwards [lt_mem_nhds h] with y hy
      simp only [activeWeight,outerWeight,ite_eq_right hy.not_gt]
    obtain ⟨dw,hd,hm⟩ := must_sell_low_signs hs hs' hK
    exact ⟨dw,hd.congr_of_eventuallyEq he,by rwa [he.eq_of_nhds]⟩

end
end ShiftedAuction.OuterField
