module
public import ShiftedAuction.LowField
import Mathlib.Tactic

/-! Away from level zero and the upper corner, the explicit entries are
continuous functions on compact boxes of scalar parameters. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set

local macro "cont_formula" hb:ident hf:ident hk:ident : tactic => `(tactic|
  repeat' first
    | assumption
    | exact continuousAt_const
    | apply ContinuousAt.comp' (Continuous.continuousAt $hb)
    | apply ContinuousAt.comp' (Continuous.continuousAt $hf)
    | apply ContinuousAt.comp' (Continuous.continuousAt $hk)
    | apply ContinuousAt.inv₀
    | apply ContinuousAt.add
    | apply ContinuousAt.sub
    | apply ContinuousAt.mul
    | apply ContinuousAt.div
    | apply ContinuousAt.pow
    | apply ContinuousAt.neg
    | exact (continuous_apply _).continuousAt
    | (solve | norm_num))

private def compactLow (a : Fin 6 → ℝ) := lowFirst (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)

set_option maxHeartbeats 1000000 in
theorem low_compact_bound : ∃ K : ℝ, ∀ s p x y w d : ℝ,
    s ∈ Icc (1/8:ℝ) (1/3) → p ∈ Icc 0 1 → x ∈ Icc 0 1 → y ∈ Icc 0 1 →
    w ∈ Icc 0 1 → d ∈ Icc 0 100 → |lowFirst s p x y w d| ≤ K := by
  let a : Fin 6 → ℝ := ![1/8,0,0,0,0,0]
  let b : Fin 6 → ℝ := ![1/3,1,1,1,1,100]
  have hc : ContinuousOn compactLow (Icc a b) := by
    intro t ht
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    have ev (i : Fin 6) : ContinuousAt (fun x : Fin 6 → ℝ => x i) t := (continuous_apply i).continuousAt
    have hs : 0 < t 0 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) (ht.1 0)
    have hT : t 0 ≤ 1/3 := ht.2 0
    have hP := (bandPrimitive_pos_small hs hT).ne'
    have hS := hs.ne'
    have hSq := pow_ne_zero 2 hP
    have hSS := pow_ne_zero 2 hS
    have hD := mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hS
    apply ContinuousAt.continuousWithinAt
    unfold compactLow lowFirst blendLevel blendPosition lowLevel lowPosition stripMember bandTail radial
    have hB : Continuous bandPrimitive := by unfold bandPrimitive; fun_prop
    have hF : Continuous bandProfile := by unfold bandProfile; fun_prop
    have hK : Continuous bandSlopeMagnitude := by unfold bandSlopeMagnitude; fun_prop
    cont_formula hB hF hK
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨K,fun s p x y w d hs hp hx hy hw hd => ?_⟩
  apply hK ![s,p,x,y,w,d]
  constructor
  · intro i; fin_cases i <;> first | exact hs.1 | exact hp.1 | exact hx.1 | exact hy.1 | exact hw.1 | exact hd.1
  · intro i; fin_cases i <;> first | exact hs.2 | exact hp.2 | exact hx.2 | exact hy.2 | exact hw.2 | exact hd.2

private def compactMiddle (a : Fin 5 → ℝ) : ℝ :=
  3*a 1/2-1/2 - stripLevelDerivative (a 0) (a 1) (a 3) +
      stripLevelDerivative (a 0) (a 2) (a 4) + stripPositionDerivative (a 0) (a 2) (a 4)

set_option maxHeartbeats 1000000 in
theorem middle_compact_bound : ∃ K : ℝ, ∀ (w : ℝ → ℝ) (h l : ℝ × ℝ),
    1/3 ≤ sumValue h → sumValue h < 1 → 1/3 ≤ rho l →
    h.1 ∈ Icc 0 1 → h.2 ∈ Icc 0 1 → l.1 ∈ Icc 0 1 → l.2 ∈ Icc 0 1 →
    |(field w h l).1| ≤ K := by
  let a : Fin 5 → ℝ := ![1/3,0,0,0,0]
  let b : Fin 5 → ℝ := ![1,1,1,1,1]
  have hc : ContinuousOn compactMiddle (Icc a b) := by
    intro t ht
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    have ev (i : Fin 5) : ContinuousAt (fun x : Fin 5 → ℝ => x i) t := (continuous_apply i).continuousAt
    have h := (primitive_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (ht.1 0))).ne'
    have hsq := pow_ne_zero 2 h
    have hF := (show Differentiable ℝ outerProfile from fun x => (hasDerivAt_outerProfile x).differentiableAt).continuous
    have hB := (show Differentiable ℝ outerPrimitive from fun x => (hasDerivAt_outerPrimitive x).differentiableAt).continuous
    have hK := slope_continuous
    apply ContinuousAt.continuousWithinAt
    unfold compactMiddle stripLevelDerivative stripPositionDerivative tail
    cont_formula hB hF hK
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨K,fun w h l hs ht hr hp hq hx hy => ?_⟩
  rw [middle_field_first w hs ht hr]
  apply hK ![sumValue h,h.1,h.2,l.1,l.2]
  constructor
  · intro i; fin_cases i <;> first | exact hs | exact hp.1 | exact hq.1 | exact hx.1 | exact hy.1
  · intro i; fin_cases i <;> first | exact ht.le | exact hp.2 | exact hq.2 | exact hx.2 | exact hy.2

end
end
end ShiftedAuction.OuterField
