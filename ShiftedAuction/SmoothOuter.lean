module

public import ShiftedAuction.TieTrace

/-! Differentiability of the actual exterior stream off its finitely many
winner-level cuts. Along a tie this supplies the differentiability required
by the component-sum identity. -/

namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Filter Topology

private theorem diff_switch {x k : ℝ} {f g : ℝ → ℝ} (hk : x ≠ k)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun z => if z ≤ k then f z else g z) x := by
  rcases lt_or_gt_of_ne hk with h | h
  · apply hf.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_left hy.le
  · apply hg.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact ite_eq_right hy.not_ge

def interiorKnots : Finset ℝ := {1/8,11/80,3/20,13/80,7/40,19/100,1/5}

theorem weight_differentiable_off_knots {x : ℝ} (hx : 0 < x) (hK : x ∉ interiorKnots) :
    DifferentiableAt ℝ outerWeight x := by
  simp only [interiorKnots,Finset.mem_insert,Finset.mem_singleton,not_or] at hK
  rcases hK with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  rcases lt_or_gt_of_ne h₂ with h | h
  · apply (hasDerivAt_interfaceWeight hx.ne').differentiableAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_left hy
  · have htab : DifferentiableAt ℝ tableWeight x := by
      unfold tableWeight
      apply diff_switch h₁ (by fun_prop)
      apply diff_switch h₂ (by fun_prop)
      apply diff_switch h₃ (by fun_prop)
      apply diff_switch h₄ (by fun_prop)
      apply diff_switch h₅ (by fun_prop)
      apply diff_switch h₆ (by fun_prop)
      exact diff_switch h₇ (by fun_prop) (by fun_prop)
    apply htab.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact ite_eq_right hy.not_gt

private theorem strip_diffAt {h : ℝ × ℝ} (hs : 0 < sumValue h)
    (p : ℝ × ℝ → ℝ) (hp : DifferentiableAt ℝ p h) (x : ℝ) :
    DifferentiableAt ℝ (fun H => strip (sumValue H) (p H) x) h := by
  have hP : Differentiable ℝ outerProfile := fun t => (hasDerivAt_outerProfile t).differentiableAt
  have hI : Differentiable ℝ outerPrimitive := fun t => (hasDerivAt_outerPrimitive t).differentiableAt
  have hn := (primitive_pos hs).ne'
  unfold strip tail
  have hSum : DifferentiableAt ℝ sumValue h := by unfold sumValue; fun_prop
  fun_prop (disch := assumption)

theorem stream_differentiable_below_one {h l : ℝ × ℝ} (hs : 0 < sumValue h)
    (hs' : sumValue h < 1) (hr : 1/3 ≤ rho l) (hK : sumValue h ∉ interiorKnots) :
    DifferentiableAt ℝ (fun H => stream outerWeight H l) h := by
  have hSum : DifferentiableAt ℝ sumValue h := by unfold sumValue; fun_prop
  have hd₁ := strip_diffAt hs Prod.fst (by fun_prop) l.1
  have hd₂ := strip_diffAt hs Prod.snd (by fun_prop) l.2
  have hweight := (weight_differentiable_off_knots hs hK).comp h hSum
  have hcut : sumValue h ≠ 1/5 := fun he => hK (by rw [he]; simp [interiorKnots])
  rcases lt_or_gt_of_ne hcut with hk | hk
  · have hR (p : ℝ × ℝ → ℝ) (hp : DifferentiableAt ℝ p h) :
        DifferentiableAt ℝ (fun H => radial (sumValue H) (p H)) h := by
      unfold radial
      have hn : (2:ℝ)*sumValue h ≠ 0 := mul_ne_zero (by norm_num) hs.ne'
      fun_prop (disch := assumption)
    have ha (p : ℝ × ℝ → ℝ) (hp : DifferentiableAt ℝ p h) (x : ℝ) :
        DifferentiableAt ℝ (fun H => (1-outerWeight (sumValue H))*radial (sumValue H) (p H) +
          outerWeight (sumValue H)*strip (sumValue H) (p H) x) h := by
      exact (((differentiableAt_const (c := (1:ℝ))).sub hweight).mul (hR p hp)).add
        (hweight.mul (strip_diffAt hs p hp x))
    apply ((ha Prod.fst (by fun_prop) l.1).sub (ha Prod.snd (by fun_prop) l.2)).congr_of_eventuallyEq
    filter_upwards [hSum.continuousAt (gt_mem_nhds hk)] with H hH
    simp only [stream,ite_eq_right hr.not_gt,alpha,ite_eq_left (show sumValue H ≤ 1/5 from hH.le)]
    rfl
  · apply (hd₁.sub hd₂).congr_of_eventuallyEq
    filter_upwards [hSum.continuousAt (lt_mem_nhds hk),hSum.continuousAt (gt_mem_nhds hs')] with H hH hH'
    simp only [stream,ite_eq_right hr.not_gt,alpha,ite_eq_right (show ¬sumValue H ≤ 1/5 from hH.not_ge),
      ite_eq_left (show sumValue H ≤ 1 from hH'.le)]
    rfl

theorem field_sum_on_regular_tie {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hk : s ∉ interiorKnots) (p q : ℝ) :
    (field outerWeight (p,s-p) (q,s-q)).1 + (field outerWeight (p,s-p) (q,s-q)).2 =
      3*s/2-1 + blendedTie s p q := by
  have he : sumValue (p,s-p) = s := by simp [sumValue]
  have hr : 1/3 ≤ rho (q,s-q) := by dsimp [rho,sumValue]; linarith
  exact field_sum_on_tie hs hs'.le p q (stream_differentiable_below_one (by rwa [he])
    (by rwa [he]) hr (by rwa [he]))

end
end
end ShiftedAuction.OuterField
