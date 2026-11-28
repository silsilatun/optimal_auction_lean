module
public import ShiftedAuction.CornerRectangle
import Mathlib.Tactic

/-! # Green's formula for Lipschitz coefficients

Mixed partial derivatives of the outer stream may jump at a profile knot.
Only the almost-everywhere divergence enters this formula. The coefficients
and the test admit ordinary absolutely continuous restrictions to every
coordinate segment.
-/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open MeasureTheory Set

def coordDerivX (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) := deriv (fun t => v (t,q.2)) q.1
def coordDerivY (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) := deriv (fun t => v (q.1,t)) q.2

private theorem rectVertical {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {v Q : ℝ × ℝ → ℝ} (hv : LocallyLipschitz v) (hQ : LocallyLipschitz Q) :
    let R := Ioc a b ×ˢ Ioc c d
    (∫ q in R,Q q*coordDerivY v q) + (∫ q in R,v q*coordDerivY Q q) =
      ∫ x in a..b,Q (x,d)*v (x,d)-Q (x,c)*v (x,c) := by
  have subrect : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hi := (weightedPartial_integrable hv hQ.continuous a b c d).mono_set subrect
  have hj := (weightedPartial_integrable hQ hv.continuous a b c d).mono_set subrect
  dsimp only [coordDerivY]
  have isum : IntegrableOn (fun q : ℝ × ℝ => Q q * deriv (fun r => v (q.1,r)) q.2+
      v q*deriv (fun r => Q (q.1,r)) q.2) (Ioc a b ×ˢ Ioc c d) := hi.add hj
  rw [← integral_add hi hj, rectangleIntegral hab hcd isum]
  apply intervalIntegral.integral_congr
  intro x _
  have v' := sliceAC hv x c d
  have Q' := sliceAC hQ x c d
  have h₁ : IntervalIntegrable (fun y => Q (x,y)*deriv (fun r => v (x,r)) y) volume c d :=
    v'.intervalIntegrable_deriv.continuousOn_mul
    (hQ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have h₂ : IntervalIntegrable (fun y => v (x,y)*deriv (fun r => Q (x,r)) y) volume c d :=
    Q'.intervalIntegrable_deriv.continuousOn_mul
    (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  dsimp only
  rw [intervalIntegral.integral_add h₁ h₂, Q'.integral_mul_deriv_eq_deriv_mul v']
  have hcomm : (∫ y in c..d, v (x,y)*deriv (fun r => Q (x,r)) y) =
      ∫ y in c..d, deriv (fun r => Q (x,r)) y*v (x,y) := by
    apply intervalIntegral.integral_congr
    exact fun y _ => mul_comm _ _
  rw [hcomm]
  ring

private theorem rectHorizontal {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {v P : ℝ × ℝ → ℝ} (hv : LocallyLipschitz v) (hP : LocallyLipschitz P) :
    let R := Ioc a b ×ˢ Ioc c d
    (∫ q in R,P q*coordDerivX v q) + (∫ q in R,v q*coordDerivX P q) =
      ∫ y in c..d,P (b,y)*v (b,y)-P (a,y)*v (a,y) := by
  have hs : LocallyLipschitz (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (show ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) from
      contDiff_snd.prodMk contDiff_fst).locallyLipschitz
  have h := rectVertical hcd hab (hv.comp hs) (hP.comp hs)
  have hset : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' (Ioc a b ×ˢ Ioc c d) =
      Ioc c d ×ˢ Ioc a b := by
    ext q
    exact and_comm
  have hm : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hswap (f : ℝ × ℝ → ℝ) : (∫ q in Ioc a b ×ˢ Ioc c d, f q) =
      ∫ q in Ioc c d ×ˢ Ioc a b, f q.swap := by
    simpa only [hset] using (hm.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      f (Ioc a b ×ˢ Ioc c d)).symm
  dsimp only
  rw [hswap (fun q => P q*coordDerivX v q),hswap (fun q => v q*coordDerivX P q)]
  exact h

/-- Divergence identity on a parameter rectangle under a weak derivative
hypothesis. At a profile knot the values assigned to second derivatives can
be chosen freely if the knot has area zero. -/
theorem rectangle_flux_ae {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {v P Q D : ℝ × ℝ → ℝ} (hv : LocallyLipschitz v) (hP : LocallyLipschitz P)
    (hQ : LocallyLipschitz Q)
    (hdiv : (fun q => coordDerivX P q + coordDerivY Q q) =ᵐ[volume.restrict (Ioc a b ×ˢ Ioc c d)] D) :
    let R := Ioc a b ×ˢ Ioc c d
    (∫ q in R, P q*coordDerivX v q + Q q*coordDerivY v q) =
      (∫ y in c..d,P (b,y)*v (b,y)-P (a,y)*v (a,y)) +
      (∫ x in a..b,Q (x,d)*v (x,d)-Q (x,c)*v (x,c)) - ∫ q in R,D q*v q := by
  let R := Ioc a b ×ˢ Ioc c d
  have subrect : R ⊆ Icc a b ×ˢ Icc c d := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have iP := (weightedPartial_first_integrable hv hP.continuous a b c d).mono_set subrect
  have iQ := (weightedPartial_integrable hv hQ.continuous a b c d).mono_set subrect
  have iD₁ := (weightedPartial_first_integrable hP hv.continuous a b c d).mono_set subrect
  have iD₂ := (weightedPartial_integrable hQ hv.continuous a b c d).mono_set subrect
  have hx := rectHorizontal hab hcd hv hP
  have hy := rectVertical hab hcd hv hQ
  have hD : (∫ q in R,D q*v q) =
      (∫ q in R,v q*coordDerivX P q) + ∫ q in R,v q*coordDerivY Q q := by
    dsimp only [coordDerivX,coordDerivY] at hdiv ⊢
    rw [← integral_add iD₁ iD₂]
    apply integral_congr_ae
    filter_upwards [hdiv] with q hq
    rw [← hq]
    ring
  dsimp only [R,coordDerivX,coordDerivY] at hx hy hD iP iQ ⊢
  rw [integral_add iP iQ,hD]
  linarith only [hx,hy]

end
end
end ShiftedAuction.Boundary
