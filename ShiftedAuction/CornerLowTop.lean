module

public import ShiftedAuction.RegularProfile
import Mathlib.Tactic

/-! # The outer top stream for an opponent below reserve

Both terminal profile factors vanish. The resulting smooth expression has
no quotient by the shrinking length of a level and extends to the vertex.
-/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Filter Topology

private theorem profile_zero_past {x : ℝ} (hx : 1/3 < x) : outerProfile x = 0 := by
  simp only [outerProfile,ite_eq_right (not_lt.mpr (show -(1:ℝ)/3 ≤ x by linarith)),
    ite_eq_right (not_le.mpr hx)]

theorem low_top_stream (weight : ℝ → ℝ) {l h : ℝ × ℝ}
    (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2) (hl : sumValue l ≤ 1/3) (hh : 1 < sumValue h) :
    stream weight h l = (1-h.2)*outerProfile (h.1-l.1) -
      (1-h.1)*outerProfile (h.2-l.2) := by
  unfold sumValue at hl hh
  have hr : ¬rho l < 1/3 := by dsimp [rho,sumValue]; linarith
  have h₁ := profile_zero_past (x := 1-l.1) (by linarith)
  have h₂ := profile_zero_past (x := 1-l.2) (by linarith)
  simp only [stream,ite_eq_right hr,alpha,sumValue,ite_eq_right (show ¬h.1+h.2 ≤ 1/5 by
    linarith),ite_eq_right (not_le.mpr hh),top,h₁,h₂]
  ring

/-- Formula valid up to and including the top vertex. -/
theorem low_top_field (weight : ℝ → ℝ) {l h : ℝ × ℝ}
    (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2) (hl : sumValue l ≤ 1/3) (hh : 1 < sumValue h) :
    field weight h l =
      (3*h.1/2-1/2+outerProfile (h.1-l.1)+(1-h.1)*outerKappa (h.2-l.2),
       3*h.2/2-1/2+outerProfile (h.2-l.2)+(1-h.2)*outerKappa (h.1-l.1)) := by
  have hy := ((hasDerivAt_id h.2).const_sub 1).mul_const (outerProfile (h.1-l.1))
  have hky := (hasDerivAt_outerProfile (h.2-l.2)).comp h.2 ((hasDerivAt_id h.2).sub_const l.2)
  have hsy := (hy.sub (hky.const_mul (1-h.1))).congr_of_eventuallyEq (f₁ := fun y => stream weight (h.1,y) l)
    (by
      have he : ∀ᶠ y in 𝓝 h.2, 1 < h.1+y :=
        (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds hh)
      filter_upwards [he] with y h
      exact low_top_stream weight hl₁ hl₂ hl h)
  have hx := ((hasDerivAt_id h.1).const_sub 1).mul_const (outerProfile (h.2-l.2))
  have hkx := (hasDerivAt_outerProfile (h.1-l.1)).comp h.1 ((hasDerivAt_id h.1).sub_const l.1)
  have hsx := ((hkx.const_mul (1-h.2)).sub hx).congr_of_eventuallyEq (f₁ := fun x => stream weight (x,h.2) l)
    (by
      have he : ∀ᶠ x in 𝓝 h.1, 1 < x+h.2 :=
        (continuousAt_id.add continuousAt_const).eventually (lt_mem_nhds hh)
      filter_upwards [he] with x h
      exact low_top_stream weight hl₁ hl₂ hl h)
  unfold field
  rw [hsy.deriv, hsx.deriv]
  try dsimp
  congr 1 <;> ring

/-- The two partial derivatives add to the constant density three. -/
theorem low_top_divergence (l h : ℝ × ℝ) :
    deriv (fun x => 3*x/2-1/2+outerProfile (x-l.1)+(1-x)*outerKappa (h.2-l.2)) h.1 +
    deriv (fun y => 3*y/2-1/2+outerProfile (y-l.2)+(1-y)*outerKappa (h.1-l.1)) h.2 = 3 := by
  have d (u a k : ℝ) :
      deriv (fun x => 3*x/2-1/2+outerProfile (x-a)+(1-x)*k) u =
        3/2+outerKappa (u-a)-k := by
    have hP := (hasDerivAt_outerProfile (u-a)).comp u ((hasDerivAt_id u).sub_const a)
    have H := (((((hasDerivAt_id u).const_mul 3).div_const 2).sub_const (1/2)).add hP).add
      (((hasDerivAt_id u).const_sub 1).mul_const k)
    exact H.deriv.trans (by ring)
  rw [d,d]
  ring

theorem low_top_field_divergence (weight : ℝ → ℝ) {l h : ℝ × ℝ}
    (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2) (hl : sumValue l ≤ 1/3) (hh : 1 < sumValue h) :
    deriv (fun x => (field weight (x,h.2) l).1) h.1 +
      deriv (fun y => (field weight (h.1,y) l).2) h.2 = 3 := by
  have hx : (fun x => (field weight (x,h.2) l).1) =ᶠ[𝓝 h.1]
      fun x => 3*x/2-1/2+outerProfile (x-l.1)+(1-x)*outerKappa (h.2-l.2) := by
    have he : ∀ᶠ x in 𝓝 h.1, 1 < x+h.2 :=
      (continuousAt_id.add continuousAt_const).eventually (lt_mem_nhds hh)
    filter_upwards [he] with x hx
    exact congrArg Prod.fst (low_top_field weight (h := (x,h.2)) hl₁ hl₂ hl hx)
  have hy : (fun y => (field weight (h.1,y) l).2) =ᶠ[𝓝 h.2]
      fun y => 3*y/2-1/2+outerProfile (y-l.2)+(1-y)*outerKappa (h.1-l.1) := by
    have he : ∀ᶠ y in 𝓝 h.2, 1 < h.1+y :=
      (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds hh)
    filter_upwards [he] with y hy
    exact congrArg Prod.snd (low_top_field weight (h := (h.1,y)) hl₁ hl₂ hl hy)
  rw [hx.deriv_eq,hy.deriv_eq,low_top_divergence]

theorem low_top_boundary (weight : ℝ → ℝ) {l : ℝ × ℝ}
    (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2) (hl : sumValue l ≤ 1/3) {y : ℝ} (hy : 0 < y) :
    (field weight (1,y) l).1 = 1 ∧ (field weight (y,1) l).2 = 1 := by
  have h₁ : 1 < sumValue (1,y) := by dsimp [sumValue]; linarith
  have h₂ : 1 < sumValue (y,1) := by dsimp [sumValue]; linarith
  rw [low_top_field weight hl₁ hl₂ hl h₁,low_top_field weight hl₁ hl₂ hl h₂]
  unfold sumValue at hl
  have hx₁ := profile_zero_past (x := 1-l.1) (by linarith)
  have hx₂ := profile_zero_past (x := 1-l.2) (by linarith)
  norm_num [hx₁,hx₂]

end
end
end ShiftedAuction.OuterField
