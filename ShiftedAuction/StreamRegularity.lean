module
public import ShiftedAuction.SmoothOuter
import Mathlib.Tactic

namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Filter Set Topology

theorem table_differentiable_regular {x : ℝ} (h : x ∉ interiorKnots) :
    DifferentiableAt ℝ tableWeight x := by
  simp only [interiorKnots,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have neighbor (k : ℝ) (hk : x ≠ k) : ∀ᶠ t in 𝓝 x, (t ≤ k ↔ x ≤ k) := by
    rcases lt_or_gt_of_ne hk with h | h
    · filter_upwards [gt_mem_nhds h] with t ht
      simp [ht.le,h.le]
    · filter_upwards [lt_mem_nhds h] with t ht
      simp [ht.not_ge,h.not_ge]
  let f := fun t : ℝ =>
    if x ≤ 1/8 then 0 else if x ≤ 11/80 then (257/10)*(t-1/8)
    else if x ≤ 3/20 then 257/800+(37/2)*(t-11/80)
    else if x ≤ 13/80 then 221/400+(27/2)*(t-3/20)
    else if x ≤ 7/40 then 577/800+(99/10)*(t-13/80)
    else if x ≤ 19/100 then 169/200+(27/4)*(t-7/40)
    else if x ≤ 1/5 then 757/800+(43/8)*(t-19/100) else 1
  have hf : DifferentiableAt ℝ f x := by unfold f; split_ifs <;> fun_prop
  apply hf.congr_of_eventuallyEq
  filter_upwards [neighbor _ h₁,neighbor _ h₂,neighbor _ h₃,neighbor _ h₄,
    neighbor _ h₅,neighbor _ h₆,neighbor _ h₇] with t a b c d e j g
  simp only [f,tableWeight,a,b,c,d,e,j,g]

/-- At a fixed loser, both partial derivatives exist at every regular
winner level in the open square. The cut at one third is a loser-level cut. -/
theorem stream_regular {h l : ℝ × ℝ} {w : ℝ → ℝ}
    (hs : 0 < sumValue h) (hs' : sumValue h < 2)
    (h₁ : sumValue h ≠ 1) (h₅ : sumValue h ≠ 1/5)
    (hw : DifferentiableAt ℝ w (sumValue h)) :
    DifferentiableAt ℝ (fun q => stream w q l) h := by
  have hp : Differentiable ℝ outerProfile := fun x => (hasDerivAt_outerProfile x).differentiableAt
  have hI : Differentiable ℝ outerPrimitive := fun x => (hasDerivAt_outerPrimitive x).differentiableAt
  have hS : DifferentiableAt ℝ sumValue h := by unfold sumValue; fun_prop
  have hn := (primitive_pos hs).ne'
  have hm := (primitive_pos (sub_pos.mpr hs')).ne'
  have hW := hw.comp h hS
  have ht (P : ℝ × ℝ → ℝ) (hP : DifferentiableAt ℝ P h) (x : ℝ) :
      DifferentiableAt ℝ (fun q => top (sumValue q) (P q) x) h := by
    unfold top tail
    fun_prop (disch := assumption)
  have hu (P : ℝ × ℝ → ℝ) (hP : DifferentiableAt ℝ P h) (x : ℝ) :
      DifferentiableAt ℝ (fun q => strip (sumValue q) (P q) x) h := by
    unfold strip tail
    fun_prop (disch := assumption)
  have ha (P : ℝ × ℝ → ℝ) (hP : DifferentiableAt ℝ P h) (x : ℝ) :
      DifferentiableAt ℝ (fun q => alpha w (sumValue q) (P q) x) h := by
    rcases lt_or_gt_of_ne h₅ with hc | hc
    · have hR : DifferentiableAt ℝ (fun q => radial (sumValue q) (P q)) h := by
        have hne := mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hs.ne'
        unfold radial
        fun_prop (disch := assumption)
      apply ((((differentiableAt_const (c := (1:ℝ))).sub hW).mul hR).add
        (hW.mul (hu P hP x))).congr_of_eventuallyEq
      filter_upwards [hS.continuousAt (gt_mem_nhds hc)] with q hq
      exact ite_eq_left hq.le
    · rcases lt_or_gt_of_ne h₁ with hlow | hhigh
      · apply (hu P hP x).congr_of_eventuallyEq
        filter_upwards [hS.continuousAt (lt_mem_nhds hc),hS.continuousAt (gt_mem_nhds hlow)]
          with q hq hq'
        simp only [alpha, ite_eq_right hq.not_ge, ite_eq_left hq'.le]
      · apply (ht P hP x).congr_of_eventuallyEq
        filter_upwards [hS.continuousAt (lt_mem_nhds hc),hS.continuousAt (lt_mem_nhds hhigh)]
          with q hq hq'
        simp only [alpha, ite_eq_right hq.not_ge, ite_eq_right hq'.not_ge]
  by_cases hblock : rho l < 1/3
  · have hC : DifferentiableAt ℝ (fun q => correction q l) h := by
      unfold correction
      simp only [div_eq_mul_inv]
      fun_prop
    simp only [stream,ite_eq_left hblock]
    exact ((ht Prod.fst (by fun_prop) _).sub (ht Prod.snd (by fun_prop) _)).add
      ((differentiableAt_const (c := correctionWeight (rho l))).mul hC)
  · simp only [stream,ite_eq_right hblock]
    exact (ha Prod.fst (by fun_prop) _).sub (ha Prod.snd (by fun_prop) _)

end
end
end ShiftedAuction.OuterField
