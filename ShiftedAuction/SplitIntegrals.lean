import ShiftedAuction.SplitFlux
import ShiftedAuction.OuterEdges
import ShiftedAuction.CornerPolygon
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace ShiftedAuction
open Menu Set MeasureTheory Boundary
open scoped NNReal

def splitField (k : Allocation) (q : ℝ × ℝ) :=
  (splitEntry k.1 q.1,splitEntry k.2 q.2)

theorem split_physical_flux {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (k : Allocation)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    let R := Ioc a b ×ˢ Ioc c d
    (∫ q in R,fderiv ℝ v q (splitField k q)) + 3*∫ q in R,v q =
      (∫ y in c..d,splitEntry k.1 b*v (b,y)-splitEntry k.1 a*v (a,y)) +
      (∫ x in a..b,splitEntry k.2 d*v (x,d)-splitEntry k.2 c*v (x,c)) := by
  let R := Ioc a b ×ˢ Ioc c d
  have subR : R ⊆ Icc a b ×ˢ Icc c d := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have h₁ : Continuous (fun q : ℝ × ℝ => splitEntry k.1 q.1) := by unfold splitEntry; fun_prop
  have h₂ : Continuous (fun q : ℝ × ℝ => splitEntry k.2 q.2) := by unfold splitEntry; fun_prop
  have i₁ := (weightedPartial_first_integrable hv.locallyLipschitz h₁ a b c d).mono_set subR
  have i₂ := (weightedPartial_integrable hv.locallyLipschitz h₂ a b c d).mono_set subR
  let F := fun q : ℝ × ℝ => splitEntry k.1 q.1*deriv (fun t => v (t,q.2)) q.1+
    splitEntry k.2 q.2*deriv (fun t => v (q.1,t)) q.2
  have he : (∫ q in R,fderiv ℝ v q (splitField k q)) = ∫ q in R,F q := by
    apply integral_congr_ae
    have hd : ∀ᵐ q : ℝ × ℝ ∂volume, DifferentiableAt ℝ v q := by
      rw [Measure.volume_eq_prod]; exact hv.ae_differentiableAt
    filter_upwards [ae_restrict_of_ae hd] with q hq
    have ex := (hq.hasFDerivAt.comp_hasDerivAt q.1
      (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))).deriv
    have ey := (hq.hasFDerivAt.comp_hasDerivAt q.2
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))).deriv
    change deriv (fun t => v (t,q.2)) q.1 = _ at ex
    change deriv (fun t => v (q.1,t)) q.2 = _ at ey
    unfold F
    rw [ex,ey,show splitField k q = splitEntry k.1 q.1 • ((1,0):ℝ × ℝ)+
        splitEntry k.2 q.2 • ((0,1):ℝ × ℝ) by ext <;> simp [splitField],
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have im : IntegrableOn (fun q : ℝ × ℝ => 3*v q) R :=
    ((continuous_const.mul hv.continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) (μ := volume)).mono_set subR
  have hb := split_rectangle_flux hab hcd k hv.locallyLipschitz
  change (∫ q in R,fderiv ℝ v q (splitField k q)) + _ = _
  rw [he,rectangleIntegral hab hcd (show IntegrableOn F R from i₁.add i₂)]
  rw [← rectangleIntegral hab hcd im,integral_const_mul] at hb
  linarith only [hb]

end ShiftedAuction
