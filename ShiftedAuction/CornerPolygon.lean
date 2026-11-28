module

public import ShiftedAuction.CornerCell
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic

/-! # Integration by parts along polygonal slices

The lower and upper bounds are functions of the first coordinate. Taking
the coordinate-swapped cell gives the formula for the other normal
component. The statements also apply to curved continuous bounds.
-/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal

def verticalCell (a b : ℝ) (lo hi : ℝ → ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Ioc a b ∧ q.2 ∈ Ioc (lo q.1) (hi q.1)}

theorem integral_verticalCell {a b : ℝ} {lo hi : ℝ → ℝ} (hab : a ≤ b)
    (hl : Measurable lo) (hh : Measurable hi) (hle : ∀ x ∈ Ioc a b, lo x ≤ hi x)
    {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F (verticalCell a b lo hi)) :
    (∫ q in verticalCell a b lo hi, F q) = ∫ x in a..b, ∫ y in lo x..hi x, F (x,y) := by
  let G := F ∘ levelShear.symm
  have hs : levelShear ⁻¹' levelCell a b lo hi = verticalCell a b lo hi := by
    ext ⟨s,x⟩
    exact levelShear_mem
  have hp : IntegrableOn G (levelCell a b lo hi) := by
    apply (measurePreserving_levelShear.integrableOn_comp_preimage levelShear.measurableEmbedding).mp
    simpa only [hs,G,Function.comp_assoc,MeasurableEquiv.symm_comp_self,Function.comp_id] using hF
  have h := measurePreserving_levelShear.setIntegral_preimage_emb levelShear.measurableEmbedding G
    (levelCell a b lo hi)
  simp only [hs,G,Function.comp_apply,MeasurableEquiv.symm_apply_apply] at h
  rw [h]
  change (∫ q in levelCell a b lo hi,G q) = _
  rw [integral_levelCell hab hl hh hle hp]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  change F (y+(x-y),y) = F (x,y)
  rw [show y+(x-y)=x by ring]

/-- A Lipschitz bound for the test controls the directional derivative
even at points where Lean defines the derivative to be zero. -/
theorem weighted_gradient_integrable {v P : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hv : LipschitzWith L v) (hP : Continuous P) (η : ℝ × ℝ)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) :
    IntegrableOn (fun q => P q * fderiv ℝ v q η) C := by
  have hm : Measurable (fun q => P q*fderiv ℝ v q η) :=
    hP.measurable.mul (measurable_fderiv_apply_const ℝ v η)
  have bound : IntegrableOn (fun q => ‖P q‖ * ((L:ℝ)*‖η‖)) C :=
    (hP.norm.mul continuous_const).continuousOn.integrableOn_compact hC
  apply Integrable.mono bound hm.aestronglyMeasurable
  filter_upwards with q
  have h := ((fderiv ℝ v q).le_opNorm η).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hv) (norm_nonneg η))
  change ‖P q * fderiv ℝ v q η‖ ≤ ‖‖P q‖ * ((L:ℝ)*‖η‖)‖
  rw [norm_mul,norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (norm_nonneg _)

theorem continuous_moving_interval {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {lo hi : ℝ → ℝ} (hl : Continuous lo) (hh : Continuous hi) :
    Continuous (fun x => ∫ y in lo x..hi x, F (x,y)) := by
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0:ℝ)) (f := fun x y => F (x,y)) hF hh
  have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0:ℝ)) (f := fun x y => F (x,y)) hF hl
  apply (h₁.sub h₂).congr
  intro x
  have hc : Continuous (fun y : ℝ => F (x,y)) := hF.comp (continuous_const.prodMk continuous_id)
  change (∫ y in (0:ℝ)..hi x,F (x,y)) - (∫ y in (0:ℝ)..lo x,F (x,y)) =
    (∫ y in lo x..hi x,F (x,y))
  linarith only [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (lo x)) (hc.intervalIntegrable (μ := volume) (lo x) (hi x))]

/-- Green's identity for the vertical component on a polygon with two
height bounds. Absolute continuity is required only along the vertical
segments, and the test may have interior kinks. -/
theorem verticalFlux {a b : ℝ} {lo hi : ℝ → ℝ} {P D v : ℝ × ℝ → ℝ}
    {L : ℝ≥0} (hv : LipschitzWith L v) (hab : a ≤ b) (hl : Continuous lo) (hh : Continuous hi)
    (hle : ∀ x ∈ Ioc a b, lo x ≤ hi x) (hP : Continuous P) (hD : Continuous D)
    (hP' : ∀ x ∈ Icc a b, AbsolutelyContinuousOnInterval (fun y => P (x,y)) (lo x) (hi x))
    (hder : ∀ x ∈ Icc a b, ∀ y ∈ uIcc (lo x) (hi x), deriv (fun r => P (x,r)) y = D (x,y))
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hsub : verticalCell a b lo hi ⊆ C) :
    (∫ q in verticalCell a b lo hi, P q*partialY v q) =
      (∫ x in a..b, P (x,hi x)*v (x,hi x)-P (x,lo x)*v (x,lo x)) -
      ∫ q in verticalCell a b lo hi, D q*v q := by
  let F := fun q : ℝ × ℝ => P q * deriv (fun t => v (q.1,t)) q.2
  have hd : ∀ᵐ q : ℝ × ℝ ∂volume, DifferentiableAt ℝ v q := by
    rw [Measure.volume_eq_prod]; exact hv.ae_differentiableAt
  have heq : (fun q : ℝ × ℝ => P q*partialY v q) =ᵐ[volume] F := by
    filter_upwards [hd] with q hq
    have h := (hq.hasFDerivAt.comp_hasDerivAt q.2
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))).deriv
    change deriv (fun y => v (q.1,y)) q.2 = fderiv ℝ v q (0,1) at h
    exact congrArg (fun d : ℝ => P q*d) h.symm
  have hFi := ((weighted_gradient_integrable hv hP (0,1) hC).mono_set hsub).congr_fun_ae
    (ae_restrict_of_ae heq)
  have hDi : IntegrableOn (fun q => D q*v q) (verticalCell a b lo hi) :=
    ((hD.mul hv.continuous).continuousOn.integrableOn_compact hC (μ := volume)).mono_set hsub
  have hedge {g : ℝ → ℝ} (hg : Continuous g) :
      Continuous (fun x => P (x,g x)*v (x,g x)) :=
    (hP.mul hv.continuous).comp (continuous_id.prodMk hg)
  have hei : IntervalIntegrable (fun x => P (x,hi x)*v (x,hi x)-P (x,lo x)*v (x,lo x)) volume a b :=
    ((hedge hh).sub (hedge hl)).intervalIntegrable _ _
  have hvi : IntervalIntegrable (fun x => ∫ y in lo x..hi x,D (x,y)*v (x,y)) volume a b :=
    (continuous_moving_interval (hD.mul hv.continuous) hl hh).intervalIntegrable _ _
  rw [integral_congr_ae (ae_restrict_of_ae heq),integral_verticalCell hab hl.measurable hh.measurable hle hFi,
    integral_verticalCell hab hl.measurable hh.measurable hle hDi, ← intervalIntegral.integral_sub hei hvi]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have vac : AbsolutelyContinuousOnInterval (fun y => v (x,y)) (lo x) (hi x) :=
    (hv.comp (LipschitzWith.prodMk_left x)).lipschitzOnWith.absolutelyContinuousOnInterval
  change (∫ y in lo x..hi x, P (x,y)*deriv (fun t => v (x,t)) y) = _
  rw [(hP' x hx).integral_mul_deriv_eq_deriv_mul vac]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [hder x hx y hy]

private theorem partialY_swap (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialY (v ∘ Prod.swap) q = partialX v q.swap := by
  let S := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  change (fderiv ℝ (v ∘ S) q) (0,1) = _
  rw [S.comp_right_fderiv]
  rfl

/-- The same identity for a horizontal parametrization of a polygon.
The integral is taken over the physical points in `Prod.swap ⁻¹' ...`. -/
theorem horizontalFlux {a b : ℝ} {lo hi : ℝ → ℝ} {P D v : ℝ × ℝ → ℝ}
    {L : ℝ≥0} (hv : LipschitzWith L v) (hab : a ≤ b) (hl : Continuous lo) (hh : Continuous hi)
    (hle : ∀ y ∈ Ioc a b, lo y ≤ hi y) (hP : Continuous P) (hD : Continuous D)
    (hP' : ∀ y ∈ Icc a b, AbsolutelyContinuousOnInterval (fun x => P (x,y)) (lo y) (hi y))
    (hder : ∀ y ∈ Icc a b, ∀ x ∈ uIcc (lo y) (hi y), deriv (fun r => P (r,y)) x = D (x,y))
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hsub : verticalCell a b lo hi ⊆ C) :
    (∫ q in Prod.swap ⁻¹' verticalCell a b lo hi, P q*partialX v q) =
      (∫ y in a..b, P (hi y,y)*v (hi y,y)-P (lo y,y)*v (lo y,y)) -
      ∫ q in Prod.swap ⁻¹' verticalCell a b lo hi, D q*v q := by
  have hLip : LipschitzWith L (v ∘ Prod.swap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hv.dist_le_mul x.swap y.swap
    have hdist : dist x.swap y.swap = dist x y := by simp [Prod.dist_eq,max_comm]
    exact h.trans_eq (congrArg (fun d : ℝ => (L:ℝ)*d) hdist)
  have h := verticalFlux (v := v ∘ Prod.swap) (P := P ∘ Prod.swap) (D := D ∘ Prod.swap)
    hLip hab hl hh hle (hP.comp continuous_swap) (hD.comp continuous_swap) hP' hder hC hsub
  have hm : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have swap (J : ℝ × ℝ → ℝ) :
      (∫ q in Prod.swap ⁻¹' verticalCell a b lo hi, J q) =
      ∫ q in verticalCell a b lo hi, J q.swap := by
    have eqn := hm.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      (fun q : ℝ × ℝ => J q.swap) (verticalCell a b lo hi)
    simpa only [Prod.swap_swap] using eqn
  rw [swap (fun q => P q*partialX v q),swap (fun q => D q*v q)]
  simpa only [partialY_swap,Function.comp_apply,Prod.swap_prod_mk] using h

end
end
end ShiftedAuction.Boundary
