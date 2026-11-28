module
public import ShiftedAuction.LinearTie
public import ShiftedAuction.LowCertificate

/-! The six linear transition pieces and the full component floor below level
one, off the finitely many winner-level knots. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Filter Topology

theorem linear_component_floor {piece : TransitionPiece} (hpiece : piece ∈ transitionPieces)
    {s p x y : ℝ} (h₀ : 11/80 < s) (hZ : interfaceLevel ≤ s) (hK : s ∉ interiorKnots)
    (hlo : piece.lower < s) (hhi : s < piece.upper)
    (hp : p ∈ Icc 0 s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ s) :
    -interfaceInv ≤ (field outerWeight (p,s-p) (x,y)).1 := by
  have hbounds : 0≤piece.slope ∧ piece.upper≤1/5 := by
    simp only [transitionPieces,List.mem_cons,List.not_mem_nil,or_false] at hpiece
    rcases hpiece with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have htop := hhi.trans_le hbounds.2
  have he : activeWeight outerWeight =ᶠ[𝓝 s] piece.weight := by
    filter_upwards [lt_mem_nhds h₀,lt_mem_nhds hlo,gt_mem_nhds hhi] with z hZ' hL hR
    rw [activeWeight,ite_eq_left (hR.le.trans hbounds.2),outerWeight,ite_eq_right hZ'.not_gt,
      ← piece_weight_eq_table hpiece hL.le hR.le]
  have hP : HasDerivAt piece.weight piece.slope s := by
    convert (((hasDerivAt_id s).sub_const piece.lower).const_mul piece.slope).const_add piece.initial using 1
    · rfl
    · ring
  have hW := hP.congr_of_eventuallyEq he
  apply low_component_floor_of_signs hZ (by linarith) hK hp hx hy hl hW
  · intro z hz
    rw [he.eq_of_nhds,piece_weight_eq_table hpiece hlo.le hhi.le]
    exact strip_row_density_nonneg (by linarith) htop.le hp.1 hp.2 (hx.trans hz.1) (by linarith [hz.2])
      (tableWeight_bounds _).1 (tableWeight_bounds _).2 hbounds.1
  · rw [he.eq_of_nhds]
    exact table_tieSlack_nonneg hpiece hlo.le hhi.le (by linarith [hp.2]) (by linarith [hp.1])
      hy (by linarith)

theorem inside_table {s : ℝ} (hs : 11/80 < s) (hs' : s < 1/5)
    (hk : s ∉ interiorKnots) : ∃ piece ∈ transitionPieces, piece.lower < s ∧ s < piece.upper := by
  simp only [interiorKnots,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  obtain ⟨_,_,h₃,h₄,h₅,h₆,_⟩ := hk
  rcases lt_or_gt_of_ne h₃ with h | h
  · exact ⟨⟨11/80,3/20,257/800,37/2⟩,by simp [transitionPieces],hs,h⟩
  rcases lt_or_gt_of_ne h₄ with h' | h'
  · exact ⟨⟨3/20,13/80,221/400,27/2⟩,by simp [transitionPieces],h,h'⟩
  rcases lt_or_gt_of_ne h₅ with h'' | h''
  · exact ⟨⟨13/80,7/40,577/800,99/10⟩,by simp [transitionPieces],h',h''⟩
  rcases lt_or_gt_of_ne h₆ with h''' | h'''
  · exact ⟨⟨7/40,19/100,169/200,27/4⟩,by simp [transitionPieces],h'',h'''⟩
  exact ⟨⟨19/100,1/5,757/800,43/8⟩,by simp [transitionPieces],h''',hs'⟩

theorem first_floor_below_one {s p x y : ℝ} (hZ : interfaceLevel ≤ s) (hs : s < 1)
    (hK : s ∉ interiorKnots) (hp : p ∈ Icc 0 s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : x+y ≤ s) (hf₁ : x ≤ p+1/3) (hf₂ : y ≤ s-p+1/3) :
    -interfaceInv ≤ (field outerWeight (p,s-p) (x,y)).1 := by
  by_cases hmiddle : 1/3 ≤ s
  · exact middle_component_floor hmiddle hs hp hx hy hl hf₁ hf₂
  have hs' := lt_of_not_ge hmiddle
  have hk₁ : s ≠ 11/80 := fun he => hK (by rw [he]; simp [interiorKnots])
  have hk₂ : s ≠ 1/5 := fun he => hK (by rw [he]; simp [interiorKnots])
  rcases lt_or_gt_of_ne hk₁ with h | h
  · exact exponential_component_floor hZ h hp hx hy hl
  rcases lt_or_gt_of_ne hk₂ with h' | h'
  · obtain ⟨piece,H,hL,hR⟩ := inside_table h h' hK
    exact linear_component_floor H h hZ hK hL hR hp hx hy hl
  exact pure_low_component_floor h' hs' hp hx hy hl

theorem both_floors_below_one {h l : ℝ × ℝ} (hZ : interfaceLevel ≤ sumValue h)
    (hs : sumValue h < 1) (hK : sumValue h ∉ interiorKnots)
    (hp₁ : 0≤h.1) (hp₂ : 0≤h.2) (hx : 0≤l.1) (hy : 0≤l.2) (hl : sumValue l ≤ sumValue h)
    (hf₁ : l.1 ≤ h.1+1/3) (hf₂ : l.2 ≤ h.2+1/3) :
    -interfaceInv ≤ (field outerWeight h l).1 ∧ -interfaceInv ≤ (field outerWeight h l).2 := by
  have h₁ : sumValue h-h.1 = h.2 := by unfold sumValue; ring
  have h₂ : sumValue h-h.2 = h.1 := by unfold sumValue; ring
  have ha := first_floor_below_one hZ hs hK ⟨hp₁,by unfold sumValue; linarith⟩ hx hy hl
    hf₁ (by rwa [h₁])
  have hb := first_floor_below_one hZ hs hK ⟨hp₂,by unfold sumValue; linarith⟩ hy hx
    (by unfold sumValue at hl ⊢; linarith) hf₂ (by rwa [h₂])
  rw [h₁] at ha
  rw [h₂] at hb
  exact ⟨ha,(field_swap outerWeight h l (by unfold rho; linarith)).symm ▸ hb⟩

end
end
end ShiftedAuction.OuterField
