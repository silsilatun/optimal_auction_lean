module
public import ShiftedAuction.ClippedFlux
public import ShiftedAuction.CornerBand
import Mathlib.Tactic

namespace ShiftedAuction.Boundary.AffineBand
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal

private theorem pair_eval (v : ℝ × ℝ → ℝ) (q k : ℝ × ℝ) :
    fderiv ℝ v q k = k.1*partialX v q+k.2*partialY v q := by
  calc
    _ = fderiv ℝ v q (k.1 • ((1,0):ℝ × ℝ) + k.2 • ((0,1):ℝ × ℝ)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; rfl

theorem normals (b : AffineBand) {A : ℝ × ℝ → ℝ} (hA : Differentiable ℝ A) (s u : ℝ) :
    let k := streamVector A (b.point (s,u))
    b.width s*(k.1+k.2) = b.levelFlux (A ∘ b.point) (s,u) ∧
    k.1-b.speed u*(k.1+k.2) = b.lateralFlux (A ∘ b.point) (s,u) := by
  have hs : HasDerivAt (fun t => b.point (t,u)) (b.speed u,1-b.speed u) s := by
    have hx := (b.deriv_left s).add (((b.deriv_right s).sub (b.deriv_left s)).mul_const u)
    exact HasDerivAt.prodMk hx ((hasDerivAt_id s).sub hx)
  have hu : HasDerivAt (fun t => b.point (s,t)) (b.width s,-b.width s) u := by
    have hx := ((hasDerivAt_id u).const_mul (b.width s)).const_add (b.left s)
    convert HasDerivAt.prodMk hx ((hasDerivAt_const u s).sub hx) using 1
    · rfl
    · simp
  have hq := (hA _).hasFDerivAt.comp (s,u) (b.smooth.differentiable (by decide) _).hasFDerivAt
  have dx₁ := hq.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s u))
  have dx₂ := (hA (b.point (s,u))).hasFDerivAt.comp_hasDerivAt s hs
  change HasDerivAt (fun t => A (b.point (t,u))) _ s at dx₁ dx₂
  have dx := dx₁.unique dx₂
  have dy₁ := hq.comp_hasDerivAt u (HasDerivAt.prodMk (hasDerivAt_const u s) (hasDerivAt_id u))
  have dy₂ := (hA (b.point (s,u))).hasFDerivAt.comp_hasDerivAt u hu
  change HasDerivAt (fun t => A (b.point (s,t))) _ u at dy₁ dy₂
  have dy := dy₁.unique dy₂
  have h₁ : partialX (A ∘ b.point) (s,u) = b.speed u * partialX A (b.point (s,u)) +
      (1-b.speed u)*partialY A (b.point (s,u)) := by
    unfold partialX; rw [hq.fderiv]; exact dx.trans (pair_eval A _ _)
  have h₂ : partialY (A ∘ b.point) (s,u) = b.width s * partialX A (b.point (s,u)) +
      (-b.width s)*partialY A (b.point (s,u)) := by
    unfold partialY; rw [hq.fderiv]; exact dy.trans (pair_eval A _ _)
  simp only [levelFlux,lateralFlux,h₁,h₂,streamVector]
  have hX : (b.point (s,u)).1 = b.xCoord s u := rfl
  have hY : (b.point (s,u)).2 = s-b.xCoord s u := rfl
  rw [hX,hY]
  constructor <;> ring

theorem physical_green (b : AffineBand) {a d : ℝ} (had : a ≤ d)
    (hwidth : ∀ s ∈ Ioc a d, b.left s < b.right s)
    (hbox : ∀ s ∈ Ioc a d, 0 ≤ b.left s ∧ b.right s ≤ s)
    {A v : ℝ × ℝ → ℝ} (hA : LocallyC11 A) {L : ℝ≥0} (hv : LipschitzWith L v) :
    let W := levelCell a d b.left b.right
    let B := A ∘ b.point
    let V := v ∘ b.point
    (∫ q in W, (fderiv ℝ v q) (streamVector A q)) =
      (∫ u in (0:ℝ)..1,b.levelFlux B (d,u)*V (d,u)-b.levelFlux B (a,u)*V (a,u)) +
      (∫ s in a..d,b.lateralFlux B (s,1)*V (s,1)-b.lateralFlux B (s,0)*V (s,0)) -
      3*∫ q in W,v q := by
  let W := levelCell a d b.left b.right
  let R := Ioc a d ×ˢ Ioc (0:ℝ) 1
  let B := A ∘ b.point
  let V := v ∘ b.point
  have hB := hA.comp (LocallyC11.of_contDiff b.smooth)
  have hPoint : ContDiff ℝ 1 b.point := b.smooth.of_le (by decide)
  have hV : LocallyLipschitz V := hv.locallyLipschitz.comp hPoint.locallyLipschitz
  have dx : Continuous (partialX B) := continuous_partial hB (1,0)
  have dy : Continuous (partialY B) := continuous_partial hB (0,1)
  have hP : Continuous (b.levelFlux B) := by unfold levelFlux width right left; fun_prop
  have hQ : Continuous (b.lateralFlux B) := by unfold lateralFlux xCoord width right left speed; fun_prop
  have hl : Continuous b.left := by unfold left; fun_prop
  have hr : Continuous b.right := by unfold right; fun_prop
  have compactSq : IsCompact (Icc (0:ℝ) d ×ˢ Icc (0:ℝ) d) := isCompact_Icc.prod isCompact_Icc
  have subSq := levelCell_subset_square hbox
  have subR : R ⊆ Icc a d ×ˢ Icc (0:ℝ) 1 := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have ix (e : ℝ × ℝ) := continuous_partial hA e
  have wa : Continuous (fun q => (streamVector A q).1) := by
    have := ix (0,1); unfold streamVector partialY; fun_prop
  have wb : Continuous (fun q => (streamVector A q).2) := by
    have := ix (1,0); unfold streamVector partialX; fun_prop
  have iF : IntegrableOn (fun q => fderiv ℝ v q (streamVector A q)) W :=
    (((weighted_gradient_integrable hv wa (1,0) compactSq).add
      (weighted_gradient_integrable hv wb (0,1) compactSq)).mono_set subSq).congr
        (.of_forall fun q => (pair_eval v q _).symm)
  have iV := (hv.continuous.continuousOn.integrableOn_compact compactSq (μ := volume)).mono_set subSq
  have iP := (weightedPartial_first_integrable hV hP a d 0 1).mono_set subR
  have iQ := (weightedPartial_integrable hV hQ a d 0 1).mono_set subR
  have hle := fun s hs => (hwidth s hs).le
  have grad : (∫ q in W,fderiv ℝ v q (streamVector A q)) =
      ∫ q in R,b.levelFlux B q*coordDerivX V q+b.lateralFlux B q*coordDerivY V q := by
    have iR : IntegrableOn (fun q => b.levelFlux B q*coordDerivX V q+b.lateralFlux B q*coordDerivY V q) R := iP.add iQ
    rw [rectangleIntegral had zero_le_one iR]
    rw [integral_levelCell_unit had hl.measurable hr.measurable hle iF]
    apply intervalIntegral.integral_congr_ae
    have hd : ∀ᵐ q : ℝ × ℝ ∂volume, DifferentiableAt ℝ v q := by
      rw [Measure.volume_eq_prod]; exact hv.ae_differentiableAt
    filter_upwards [ae_cellPoint hd b.left b.right] with s hs
    intro hsa
    rw [uIoc_of_le had] at hsa
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hs (sub_ne_zero.mpr (hwidth s hsa).ne')] with u hu
    intro _
    let k := streamVector A (b.point (s,u))
    have H := cell_flux_at (b.deriv_left s).differentiableAt (b.deriv_right s).differentiableAt hu k.1 k.2
    obtain ⟨hp,hq⟩ := b.normals (hA.contDiff.differentiable (by decide)) s u
    change b.width s*fderiv ℝ v (b.point (s,u)) k = _
    rw [pair_eval]
    rw [b.speed_eq] at H
    change b.width s*_ = (k.1-b.speed u*(k.1+k.2))*_+(b.width s*(k.1+k.2))*_ at H
    rw [hq,hp] at H
    exact H.trans (add_comm _ _)
  have mass : (∫ q in R,3*b.width q.1*V q) = 3*∫ q in W,v q := by
    have im : IntegrableOn (fun q : ℝ × ℝ => 3*b.width q.1*V q) R :=
      ((show Continuous (fun q : ℝ × ℝ => 3*b.width q.1*V q) by
        have := hV.continuous; unfold width; fun_prop).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) (μ := volume)).mono_set subR
    rw [rectangleIntegral had zero_le_one im,integral_levelCell_unit had hl.measurable hr.measurable hle iV,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change (∫ u in (0:ℝ)..1,(3*b.width s)*V (s,u)) =
        3*(b.width s*(∫ u in (0:ℝ)..1,V (s,u)))
    rw [intervalIntegral.integral_const_mul]
    change (3*b.width s)*(∫ u in (0:ℝ)..1,V (s,u)) = 3*(b.width s*(∫ u in (0:ℝ)..1,V (s,u)))
    ring
  exact grad.trans ((b.chart_green had hB hV).trans (by rw [mass]))

end
end
end ShiftedAuction.Boundary.AffineBand
