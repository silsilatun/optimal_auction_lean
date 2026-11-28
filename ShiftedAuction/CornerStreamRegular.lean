module
public import ShiftedAuction.RegularProfile
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # Regularity of the pieces of the outer stream

The derivative of the profile is locally Lipschitz across both profile
knots. We keep track of this property through products and composition.
-/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open Set

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuously differentiable function with locally Lipschitz
Fréchet derivative. -/
structure LocallyC11 (f : E → F) : Prop where
  contDiff : ContDiff ℝ 1 f
  gradient : LocallyLipschitz (fderiv ℝ f)

namespace LocallyC11
theorem of_contDiff {f : E → F} (h : ContDiff ℝ 2 f) : LocallyC11 f :=
  ⟨h.of_le (by decide), (h.fderiv_right (m := 1) (by decide)).locallyLipschitz⟩

set_option maxHeartbeats 450000 in
theorem comp {f : E → F} {g : F → G} (hg : LocallyC11 g) (hf : LocallyC11 f) :
    LocallyC11 (g ∘ f) := by
  refine ⟨hg.contDiff.comp hf.contDiff,?_⟩
  have he : fderiv ℝ (g ∘ f) = fun x => (fderiv ℝ g (f x)).comp (fderiv ℝ f x) := by
    funext x
    exact fderiv_comp x (hg.contDiff.differentiable (by decide) _) (hf.contDiff.differentiable (by decide) _)
  rw [he]
  have hcomp : ContDiff ℝ 1 (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1.comp p.2) :=
    contDiff_fst.clm_comp contDiff_snd
  let G' := fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1.comp p.2
  let H' := fun x => (fderiv ℝ g (f x),fderiv ℝ f x)
  have hH : LocallyLipschitz H' :=
    (hg.gradient.comp hf.contDiff.locallyLipschitz).prodMk hf.gradient
  change LocallyLipschitz (G' ∘ H')
  exact hcomp.locallyLipschitz.comp hH

theorem prodMk {f : E → F} {g : E → G} (hf : LocallyC11 f) (hg : LocallyC11 g) :
    LocallyC11 (fun x => (f x,g x)) := by
  refine ⟨hf.contDiff.prodMk hg.contDiff,?_⟩
  let J : ((E →L[ℝ] F) × (E →L[ℝ] G)) ≃ₗᵢ[ℝ] (E →L[ℝ] F × G) := ContinuousLinearMap.prodₗᵢ ℝ
  have he : fderiv ℝ (fun x => (f x,g x)) = fun x => J (fderiv ℝ f x,fderiv ℝ g x) := by
    funext x
    exact (hf.contDiff.differentiable (by decide) x).fderiv_prodMk (hg.contDiff.differentiable (by decide) x)
  rw [he]
  exact J.isometry.lipschitzWith.locallyLipschitz.comp (hf.gradient.prodMk hg.gradient)

theorem add {f g : E → ℝ} (hf : LocallyC11 f) (hg : LocallyC11 g) :
    LocallyC11 (fun x => f x+g x) :=
  (of_contDiff (show ContDiff ℝ 2 (fun q : ℝ × ℝ => q.1+q.2) by fun_prop)).comp (hf.prodMk hg)

theorem sub {f g : E → ℝ} (hf : LocallyC11 f) (hg : LocallyC11 g) :
    LocallyC11 (fun x => f x-g x) :=
  (of_contDiff (show ContDiff ℝ 2 (fun q : ℝ × ℝ => q.1-q.2) by fun_prop)).comp (hf.prodMk hg)

theorem mul {f g : E → ℝ} (hf : LocallyC11 f) (hg : LocallyC11 g) :
    LocallyC11 (fun x => f x*g x) :=
  (of_contDiff (show ContDiff ℝ 2 (fun q : ℝ × ℝ => q.1*q.2) by fun_prop)).comp (hf.prodMk hg)

theorem of_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x) (hd : LocallyLipschitz d) :
    LocallyC11 f := by
  have he : deriv f = d := funext (fun x => (hf x).deriv)
  have hc := contDiff_one_iff_deriv.mpr ⟨fun x => (hf x).differentiableAt,he ▸ hd.continuous⟩
  refine ⟨hc,?_⟩
  let J := ContinuousLinearMap.id ℝ ℝ
  have hJ : ContDiff ℝ 1 (fun r : ℝ => r • J) := contDiff_id.smul contDiff_const
  have hG : fderiv ℝ f = fun x => d x • J := by
    funext x
    ext y
    rw [fderiv_eq_smul_deriv,he]
    simp [J,smul_eq_mul,mul_comm]
  rw [hG]
  exact hJ.locallyLipschitz.comp hd

theorem inv_scalar {f : ℝ → ℝ} (hf : LocallyC11 f) (hn : ∀ x, f x ≠ 0) :
    LocallyC11 (fun x => (f x)⁻¹) := by
  have hdx : LocallyLipschitz (deriv f) := by
    have h := (show ContDiff ℝ 1 (fun T : ℝ →L[ℝ] ℝ => T 1) by fun_prop).locallyLipschitz.comp hf.gradient
    simpa only [Function.comp_def,fderiv_apply_one_eq_deriv] using h
  have hd := hf.contDiff.differentiable (by decide)
  apply LocallyC11.of_deriv (fun x => (hd x).hasDerivAt.inv (hn x))
  have hfac : LocallyLipschitz (fun x => (f x ^ 2)⁻¹) :=
    ((hf.contDiff.pow 2).inv (fun x => pow_ne_zero _ (hn x))).locallyLipschitz
  have hmul := (show ContDiff ℝ 1 (fun p : ℝ × ℝ => -p.1*p.2) by fun_prop).locallyLipschitz.comp
    (hdx.prodMk hfac)
  simpa only [Function.comp_def,div_eq_mul_inv] using hmul
end LocallyC11

/-- Clamping at ±1/3 realizes the derivative as one polynomial of a
Lipschitz argument, including both knots. -/
theorem locallyLipschitz_outerKappa : LocallyLipschitz outerKappa := by
  let C := fun x : ℝ => max (-(1:ℝ)/3) (min x (1/3))
  let P := fun x : ℝ => -(9/64)*(1-(3*x)^2)*(9-5*(3*x)^2)
  have he : outerKappa = P ∘ C := by
    funext x
    rcases lt_or_ge x (-(1:ℝ)/3) with hl | hl
    · have hx : x ≤ 1/3 := by linarith
      simp only [outerKappa,abs_le,ite_eq_right (show ¬(-((1:ℝ)/3) ≤ x ∧ x ≤ 1/3) by
        intro h; linarith [h.1]),Function.comp_apply,C,min_eq_left hx,max_eq_left hl.le,P]
      norm_num
    · rcases le_or_gt x (1/3:ℝ) with hu | hu
      · simp only [outerKappa,abs_le,ite_eq_left (show -((1:ℝ)/3) ≤ x ∧ x ≤ 1/3 by
          exact ⟨by linarith,hu⟩),Function.comp_apply,P,C,min_eq_left hu,max_eq_right hl]
      · simp only [outerKappa,abs_le,ite_eq_right (show ¬(-((1:ℝ)/3) ≤ x ∧ x ≤ 1/3) by
          intro h; linarith [h.2]),Function.comp_apply,P,C,min_eq_right hu.le,max_eq_right
          (show -(1:ℝ)/3 ≤ 1/3 by norm_num)]
        norm_num
  rw [he]
  have hP : ContDiff ℝ 1 P := by dsimp [P]; fun_prop
  exact hP.locallyLipschitz.comp ((LocallyLipschitz.id.min_const (1/3:ℝ)).const_max (-(1:ℝ)/3))

theorem locallyC11_profile : LocallyC11 outerProfile :=
  LocallyC11.of_deriv hasDerivAt_outerProfile locallyLipschitz_outerKappa

theorem locallyC11_primitive : LocallyC11 outerPrimitive :=
  LocallyC11.of_deriv hasDerivAt_outerPrimitive locallyC11_profile.contDiff.locallyLipschitz

/-- Smooth positive continuation of the level variable. On all levels
at least `a` it is the identity, removing harmless poles outside a band. -/
def positiveLevel (a x : ℝ) := a+Real.smoothTransition (2*x/a-1)*(x-a)

theorem positiveLevel_eq {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) : positiveLevel a x = x := by
  have h : 1 ≤ 2*x/a-1 := by have := (le_div_iff₀ ha).2 (show 2*a ≤ 2*x by linarith); linarith
  simp [positiveLevel,Real.smoothTransition.one_of_one_le h]

theorem positiveLevel_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < positiveLevel a x := by
  by_cases hx : a ≤ x
  · rw [positiveLevel_eq ha hx]; exact ha.trans_le hx
  by_cases hy : x ≤ a/2
  · have h : 2*x/a-1 ≤ 0 := by have := (div_le_iff₀ ha).2 (show 2*x ≤ 1*a by linarith); linarith
    simpa [positiveLevel,Real.smoothTransition.zero_of_nonpos h] using ha
  have h := mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one (x := 2*x/a-1)))
    (sub_nonneg.mpr (le_of_not_ge hx))
  unfold positiveLevel
  nlinarith

theorem contDiff_positiveLevel (a : ℝ) : ContDiff ℝ 2 (positiveLevel a) := by
  unfold positiveLevel
  fun_prop (disch := exact Real.smoothTransition.contDiff)

end
end
end ShiftedAuction.Boundary
