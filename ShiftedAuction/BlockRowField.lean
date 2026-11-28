module
public import ShiftedAuction.MiddleEdges
public import ShiftedAuction.TopCorrection
import Mathlib.Tactic

/-! Derivatives of the actual corrected top field. -/

namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open Set Filter Topology OuterField

/-- Inside the corrected block, differentiate both the top stream and the
polynomial correction with respect to the second winner coordinate. -/
theorem field_block_first {h l : ℝ × ℝ} (w : ℝ → ℝ)
    (hhi : sumValue h < 2) (hr : 0 < rho l) (hR : rho l < 1/3) :
    (field w h l).1 = 3*h.1/2-1/2
      + outerProfile (h.1-l.1) + (1-h.1)*outerKappa (h.2-l.2)
      - outerProfile (1-l.1)*topTailDerivative (2-sumValue h) (1-h.1)
      + outerProfile (1-l.2)*(topTailDerivative (2-sumValue h) (1-h.2)
        -(2-sumValue h)*outerProfile (1-h.2)/outerPrimitive (2-sumValue h))
      + correctionWeight (rho l)*(rho l)*correctionG ((1-h.1)/rho l) ((1-h.2)/rho l)
          ((1-l.1)/rho l) := by
  have hh := ((hasDerivAt_top_level hhi h.1 l.1).comp h.2 ((hasDerivAt_id h.2).const_add h.1)).sub
    (hasDerivAt_top_moving_position hhi l.2)
  have hd := hh.add ((correction_first_derivative h.1 h.2 l hr.ne').const_mul (correctionWeight (rho l)))
  have heq : (fun y => stream w (h.1,y) l) =ᶠ[𝓝 h.2] (fun y =>
      top (h.1+y) h.1 l.1 - top (h.1+y) y l.2 + correctionWeight (rho l)*correction (h.1,y) l) := by
    filter_upwards with y
    unfold stream
    rw [if_pos hR]
    rfl
  change 3*h.1/2-1/2-deriv (fun y => stream w (h.1,y) l) h.2 = _
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  simp only [topLevelDerivative,topPositionDerivative,sumValue,id_eq,mul_one]
  ring

/-- The three cubic polynomials of the loser-coordinate derivative. -/
def correctionL (u v b : ℝ) :=
  (1-u-v)*(17-53*b+72*b^2-36*b^3) +
    u*(1+23*b-36*b^2+12*b^3) + v*(13+3*b-72*b^2+60*b^3)

private theorem scaled_correction_derivative {R U V B : ℝ → ℝ} {t : ℝ}
    (hr : R t ≠ 0) (hR : HasDerivAt R 1 t)
    (hU : HasDerivAt U (-(U t)/(R t)) t) (hV : HasDerivAt V (-(V t)/(R t)) t)
    (hB : HasDerivAt B ((1-B t)/(R t)) t) :
    HasDerivAt (fun z => R z*correctionG (U z) (V z) (B z))
      (-(3/7)*U t*correctionL (U t) (V t) (B t)) t := by
  have hQ := (((hB.sub_const (1/2)).pow 2).const_mul 6).sub_const (1/2)
  have hY := ((hB.sub_const (1/2)).add ((hB.const_sub 1).mul hU)).sub ((hB.const_mul 2).mul hV)
  have hW := ((hB.sub_const (1/2)).const_mul (-9)).sub ((hQ.const_mul 2).mul hY)
  have hh := hR.mul ((hU.const_mul (3/7:ℝ)).mul hW)
  convert hh using 1
  · rfl
  · simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    dsimp
    unfold correctionL
    field_simp [hr]
    <;> ring

theorem correction_loser_derivative (u v a b : ℝ) (hr : a+b ≠ 0) :
    HasDerivAt (fun q => (q+b)*correctionG (u/(q+b)) (v/(q+b)) (q/(q+b)))
      (-(3/7)*(u/(a+b))*correctionL (u/(a+b)) (v/(a+b)) (a/(a+b))) a := by
  let R := fun q : ℝ => q+b
  have hR : HasDerivAt R 1 a := (hasDerivAt_id a).add_const b
  have hu (x : ℝ) : HasDerivAt (fun q => x/R q) (-(x/R a)/R a) a := by
    convert (hasDerivAt_const a x).div hR hr using 1
    dsimp [R]
    field_simp [hr]
    <;> ring
  have hB : HasDerivAt (fun q => q/R q) ((1-a/R a)/R a) a := by
    convert (hasDerivAt_id a).div hR hr using 1
    · rfl
    · dsimp [R]
      field_simp [hr]
      <;> ring
  exact scaled_correction_derivative (R:=R) hr hR (hu u) (hu v) hB

def complementaryField₁ (w : ℝ → ℝ) (u v a b : ℝ) :=
  (field w (1-u,1-v) (1-a,1-b)).1

private theorem complementary_fst_eq (w : ℝ → ℝ) {u v a b : ℝ} (hs : 0 < u+v)
    (hr : 0 < a+b) (hR : a+b < 1/3) :
    complementaryField₁ w u v a b = (3*(1-u)/2-1/2) + outerProfile (a-u)
      + u*outerKappa (b-v) - outerProfile a * topTailDerivative (u+v) u
      + outerProfile b*(topTailDerivative (u+v) v-(u+v)*outerProfile v/outerPrimitive (u+v))
      + correctionWeight (a+b)*((a+b)*correctionG (u/(a+b)) (v/(a+b)) (a/(a+b))) := by
  have hS : 2-sumValue (1-u,1-v) = u+v := by unfold sumValue; dsimp; ring
  have hρ : rho (1-a,1-b) = a+b := by unfold rho sumValue; dsimp; ring
  have hf := field_block_first (h:=(1-u,1-v)) (l:=(1-a,1-b)) w (by linarith) (hρ ▸ hr) (hρ ▸ hR)
  dsimp only [Prod.fst,Prod.snd] at hf
  simpa only [complementaryField₁,hS,hρ,sub_sub_cancel,
    show 1-u-(1-a) = a-u by ring,show 1-v-(1-b) = b-v by ring,mul_assoc] using hf

def blockRowSlope (u v a b : ℝ) :=
  let r := a+b
  let s := u+v
  outerKappa (a-u) - outerKappa a*topTailDerivative s u -
    (2*r+6*r^2)*correctionG (u/r) (v/r) (a/r) -
    correctionWeight r*((3/7)*(u/r)*correctionL (u/r) (v/r) (a/r))

/-- Derivative in the *complementary* first loser coordinate, so the pure
row deficit is 3/2 plus this derivative. -/
theorem actual_block_row_slope (w : ℝ → ℝ) {u v a b : ℝ}
    (hs : 0 < u+v) (hr : 0 < a+b) (hR : a+b < 1/3) :
    HasDerivAt (fun q => complementaryField₁ w u v q b) (blockRowSlope u v a b) a := by
  let s := u+v
  let F := fun q : ℝ => 3*(1-u)/2-1/2 + outerProfile (q-u) + u*outerKappa (b-v)
    - outerProfile q * topTailDerivative s u
    + outerProfile b*(topTailDerivative s v-s*outerProfile v/outerPrimitive s)
    + correctionWeight (q+b)*((q+b)*correctionG (u/(q+b)) (v/(q+b)) (q/(q+b)))
  have heq : (fun q => complementaryField₁ w u v q b) =ᶠ[𝓝 a] F := by
    filter_upwards [lt_mem_nhds (show -b < a by linarith),
      gt_mem_nhds (show a < 1/3-b by linarith)] with q hlo hhi
    exact complementary_fst_eq w hs (by linarith) (by linarith)
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  have ht := (hasDerivAt_id a).add_const b
  have hμ := ((ht.const_mul 3).const_sub 1).mul (ht.const_add 1)
  have h₁ := ((hasDerivAt_outerProfile (a-u)).comp a ((hasDerivAt_id a).sub_const u)).const_add
    (3*(1-u)/2-1/2)
  have h₂ := ((h₁.add_const (u*outerKappa (b-v))).sub
    ((hasDerivAt_outerProfile a).mul_const (topTailDerivative s u))).add_const
    (outerProfile b*(topTailDerivative s v-s*outerProfile v/outerPrimitive s))
  have H := h₂.add (hμ.mul (correction_loser_derivative u v a b hr.ne'))
  convert H using 1
  · rfl
  · dsimp [blockRowSlope,s,correctionWeight]
    ring

/-- Mirroring switches components, including at all winner-weight knots. -/
theorem field_swap_fst (w : ℝ → ℝ) (h l : ℝ × ℝ) (hr : rho l ≠ 0) :
    (field w h.swap l.swap).1 = (field w h l).2 := by
  have he : (fun y : ℝ => stream w (h.2,y) l.swap) = -(fun y : ℝ => stream w (y,h.2) l) := by
    funext y
    exact stream_mirror w (y,h.2) l hr
  change 3*h.2/2-1/2-deriv (fun y => stream w (h.2,y) l.swap) h.1 =
    3*h.2/2-1/2+deriv (fun y => stream w (y,h.2) l) h.1
  rw [he,deriv.neg,sub_neg_eq_add]

def physicalBlockDeficit (w : ℝ → ℝ) (h l : ℝ × ℝ) :=
  3 - deriv (fun x => (field w h (x,l.2)).1) l.1 - deriv (fun y => (field w h (l.1,y)).2) l.2

theorem physicalBlockDeficit_eq (w : ℝ → ℝ) {u v a b : ℝ}
    (hs : 0 < u+v) (hr : 0 < a+b) (hR : a+b < 1/3) :
    physicalBlockDeficit w (1-u,1-v) (1-a,1-b) =
      3 + blockRowSlope u v a b + blockRowSlope v u b a := by
  let h := ((1-u,1-v) : ℝ × ℝ)
  have first (u v a b : ℝ) (hs : 0 < u+v) (hr : 0 < a+b) (hR : a+b < 1/3) :
      HasDerivAt (fun x : ℝ => (field w (1-u,1-v) (x,1-b)).1) (-blockRowSlope u v a b) (1-a) := by
    have hc := (hasDerivAt_id (1-a)).const_sub 1
    have H := (actual_block_row_slope w hs hr hR)
    have hH : HasDerivAt (fun q => complementaryField₁ w u v q b) (blockRowSlope u v a b)
        (1-(1-a)) := by simpa only [sub_sub_cancel] using H
    have hc' := hH.comp (1-a) hc
    simpa only [Function.comp_def,complementaryField₁,id_eq,sub_sub_cancel,mul_neg,mul_one] using hc'
  have h₁ := first u v a b hs hr hR
  have h₂ := first v u b a (by linarith) (by linarith) (by linarith)
  have he : (fun y : ℝ => (field w h (1-a,y)).2) =ᶠ[𝓝 (1-b)]
      (fun y : ℝ => (field w (1-v,1-u) (y,1-a)).1) := by
    filter_upwards [gt_mem_nhds (show 1-b < 1+a by linarith)] with y hy
    apply (field_swap_fst w h (1-a,y) _).symm
    dsimp [rho,sumValue]
    linarith
  have h₂' := h₂.congr_of_eventuallyEq he
  unfold physicalBlockDeficit
  change 3 - deriv (fun x : ℝ => (field w (1-u,1-v) (x,1-b)).1) (1-a) -
    deriv (fun y : ℝ => (field w h (1-a,y)).2) (1-b) = _
  rw [h₁.deriv,h₂'.deriv]
  ring

end
end
end ShiftedAuction.Rows
