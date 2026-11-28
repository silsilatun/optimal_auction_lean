module
public import ShiftedAuction.LowCertificate
public import ShiftedAuction.TiePolynomial
import Mathlib.Tactic

namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Filter Set Topology

theorem table_local_piece {s : ℝ} (ha : 1/8 < s) (hb : s < 1/5)
    (hk : s ∉ interiorKnots) :
    ∃ j ∈ transitionPieces, j.lower < s ∧ s < j.upper := by
  simp only [interiorKnots, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨_,h₂,h₃,h₄,h₅,h₆,_⟩ := hk
  rcases lt_or_gt_of_ne h₂ with h | h
  · exact ⟨⟨1/8,11/80,0,257/10⟩,by simp [transitionPieces],ha,h⟩
  rcases lt_or_gt_of_ne h₃ with h' | h'
  · exact ⟨⟨11/80,3/20,257/800,37/2⟩,by simp [transitionPieces],h,h'⟩
  rcases lt_or_gt_of_ne h₄ with h | h
  · exact ⟨⟨3/20,13/80,221/400,27/2⟩,by simp [transitionPieces],h',h⟩
  rcases lt_or_gt_of_ne h₅ with h' | h'
  · exact ⟨⟨13/80,7/40,577/800,99/10⟩,by simp [transitionPieces],h,h'⟩
  rcases lt_or_gt_of_ne h₆ with h | h
  · exact ⟨⟨7/40,19/100,169/200,27/4⟩,by simp [transitionPieces],h',h⟩
  exact ⟨⟨19/100,1/5,757/800,43/8⟩,by simp [transitionPieces],h,hb⟩

def hasBoundedWeight (w : ℝ → ℝ) (s : ℝ) : Prop :=
  activeWeight w s ∈ Icc 0 1 ∧ ∃ d ∈ Icc (0:ℝ) 100, HasDerivAt (activeWeight w) d s

theorem table_bounded_weight {s : ℝ} (hs : 1/8 < s) (hk : s ∉ interiorKnots) :
    hasBoundedWeight tableWeight s := by
  have hn : s ≠ 1/5 := fun he => hk (by rw [he]; simp [interiorKnots])
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨j,hj,hl,hu⟩ := table_local_piece hs h hk
    have he : activeWeight tableWeight =ᶠ[𝓝 s] j.weight := by
      filter_upwards [gt_mem_nhds h,lt_mem_nhds hl,gt_mem_nhds hu] with u h₁ h₂ h₃
      rw [activeWeight,ite_eq_left h₁.le,piece_weight_eq_table hj h₂.le h₃.le]
    have hd : HasDerivAt j.weight j.slope s := by
      convert ((((hasDerivAt_id s).sub_const j.lower).const_mul j.slope).const_add j.initial) using 1
      · rfl
      · ring
    have hb : j.slope ∈ Icc (0:ℝ) 100 := by
      simp only [transitionPieces,List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Set.mem_Icc]
    exact ⟨by rw [activeWeight,ite_eq_left h.le]; exact tableWeight_bounds s, j.slope,hb, hd.congr_of_eventuallyEq he⟩
  · have he := pure_active tableWeight h
    exact ⟨by rw [he.eq_of_nhds]; norm_num [Set.mem_Icc],0,by norm_num [Set.mem_Icc],
      (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq he⟩

theorem reserve_bounded_weight {s : ℝ} (hs : interfaceLevel ≤ s) (hk : s ∉ interiorKnots) :
    hasBoundedWeight outerWeight s := by
  have hn : s ≠ 11/80 := fun he => hk (by rw [he]; simp [interiorKnots])
  rcases lt_or_gt_of_ne hn with h | h
  · have he := exponential_active h
    have hs₀ : 1/8 < s := interfaceLevel_bounds.1.trans_le hs
    have hp : 0 < s := by linarith
    have hw := interfaceWeight_nonneg hs
    have hw' : interfaceWeight s ≤ 1 := by unfold interfaceWeight; linarith [Real.exp_pos ((1/s^2-interfaceInv^2)/26)]
    refine ⟨he.eq_of_nhds ▸ ⟨hw,hw'⟩, _, ⟨div_nonneg (by linarith) (by positivity),?_⟩,
      (hasDerivAt_interfaceWeight hp.ne').congr_of_eventuallyEq he⟩
    apply (div_le_iff₀ (by positivity : 0 < 13*s^3)).mpr
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) hs₀.le 3
    linarith
  · have he : activeWeight outerWeight =ᶠ[𝓝 s] activeWeight tableWeight := by
      filter_upwards [lt_mem_nhds h] with t ht
      simp only [activeWeight,outerWeight,ite_eq_right ht.not_gt]
    obtain ⟨hw,d,hd,hD⟩ := table_bounded_weight (interfaceLevel_bounds.1.trans_le hs) hk
    exact ⟨he.eq_of_nhds ▸ hw,d,hd,hD.congr_of_eventuallyEq he⟩

end
end
end ShiftedAuction.OuterField
