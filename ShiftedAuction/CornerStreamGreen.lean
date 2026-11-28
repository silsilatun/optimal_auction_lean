module
public import ShiftedAuction.CornerWeakGreen
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Cancellation of the mixed stream derivatives

A differentiable stream with locally Lipschitz first derivative has
symmetric second derivative almost everywhere. This suffices for Green's
formula even if the stream crosses polynomial profile boundaries.
-/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal

theorem regular_gradient_ae {A : ℝ × ℝ → ℝ} (hA : LocallyLipschitz (fderiv ℝ A))
    (a b c d : ℝ) : ∀ᵐ q ∂volume.restrict (Ioc a b ×ˢ Ioc c d),
      DifferentiableAt ℝ (fderiv ℝ A) q := by
  let B := Icc (a-1) (b+1) ×ˢ Icc (c-1) (d+1)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact B from isCompact_Icc.prod isCompact_Icc) hA.locallyLipschitzOn
  have h : ∀ᵐ q : ℝ × ℝ ∂volume, q ∈ B → DifferentiableWithinAt ℝ (fderiv ℝ A) B q := by
    rw [Measure.volume_eq_prod]; exact hK.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc),
    ae_restrict_of_ae h] with q hq hd
  have hn : B ∈ 𝓝 q := prod_mem_nhds
    (Icc_mem_nhds (by linarith [hq.1.1]) (by linarith [hq.1.2]))
    (Icc_mem_nhds (by linarith [hq.2.1]) (by linarith [hq.2.2]))
  exact (hd (mem_of_mem_nhds hn)).differentiableAt hn

theorem stream_mixed_ae {A : ℝ × ℝ → ℝ} (hA : Differentiable ℝ A)
    (hG : LocallyLipschitz (fderiv ℝ A)) (a b c d : ℝ) :
    ∀ᵐ q ∂volume.restrict (Ioc a b ×ˢ Ioc c d), ∃ m : ℝ,
      HasDerivAt (fun r => partialY A (r,q.2)) m q.1 ∧
      HasDerivAt (fun r => partialX A (q.1,r)) m q.2 := by
  filter_upwards [regular_gradient_ae hG a b c d] with q hq
  let T := fderiv ℝ (fderiv ℝ A) q
  have hsym := second_derivative_symmetric_of_eventually_of_real
    (Eventually.of_forall (fun u => (hA u).hasFDerivAt)) hq.hasFDerivAt
    ((1,0) : ℝ × ℝ) ((0,1) : ℝ × ℝ)
  have hx := hq.hasFDerivAt.comp_hasDerivAt q.1
    (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
  have hy := hq.hasFDerivAt.comp_hasDerivAt q.2
    (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))
  have dx := hx.clm_apply (hasDerivAt_const q.1 ((0,1) : ℝ × ℝ))
  have dy := hy.clm_apply (hasDerivAt_const q.2 ((1,0) : ℝ × ℝ))
  refine ⟨T (1,0) (0,1),?_,?_⟩
  · exact dx.congr_deriv (by simp [T])
  · exact dy.congr_deriv (by simpa [T] using hsym.symm)

private theorem locAdd {f g : ℝ × ℝ → ℝ} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) : LocallyLipschitz (fun p => f p+g p) :=
  (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1+p.2) by fun_prop).locallyLipschitz.comp (hf.prodMk hg)

private theorem locSub {f g : ℝ × ℝ → ℝ} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) : LocallyLipschitz (fun p => f p-g p) :=
  (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1-p.2) by fun_prop).locallyLipschitz.comp (hf.prodMk hg)

def bandLevelFlux (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  q.1*(3*q.1/2-1)+partialY A q

def bandTransverseFlux (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  q.2-1/2-partialX A q

/-- In the normalized coordinates `(s,u)`, the Jacobian is `s` and the
divergence is therefore `3*s`. The expression works for every regular
stream, independent of its formula or its opponent parameter. -/
theorem stream_band_green {a b : ℝ} (hab : a ≤ b) {A v : ℝ × ℝ → ℝ}
    (hA : Differentiable ℝ A) (hG : LocallyLipschitz (fderiv ℝ A)) (hv : LocallyLipschitz v) :
    let R := Ioc a b ×ˢ Ioc (0:ℝ) 1
    (∫ q in R,bandLevelFlux A q*coordDerivX v q+bandTransverseFlux A q*coordDerivY v q) =
      (∫ u in (0:ℝ)..1,bandLevelFlux A (b,u)*v (b,u)-bandLevelFlux A (a,u)*v (a,u)) +
      (∫ s in a..b,bandTransverseFlux A (s,1)*v (s,1)-bandTransverseFlux A (s,0)*v (s,0)) -
      ∫ q in R,3*q.1*v q := by
  have evalLip (η : ℝ × ℝ) : LocallyLipschitz (fun q => fderiv ℝ A q η) :=
    (show ContDiff ℝ 1 (fun T : ((ℝ × ℝ) →L[ℝ] ℝ) => T η) by fun_prop).locallyLipschitz.comp hG
  have hp : LocallyLipschitz (bandLevelFlux A) :=
    locAdd (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1*(3*q.1/2-1)) by fun_prop).locallyLipschitz
      (evalLip (0,1))
  have hq : LocallyLipschitz (bandTransverseFlux A) :=
    locSub (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2-1/2) by fun_prop).locallyLipschitz
      (evalLip (1,0))
  apply rectangle_flux_ae hab (show (0:ℝ) ≤ 1 by norm_num) hv hp hq
  filter_upwards [stream_mixed_ae hA hG a b 0 1] with q hm
  obtain ⟨m,hm₁,hm₂⟩ := hm
  have dp := ((hasDerivAt_id q.1).mul
    ((((hasDerivAt_id q.1).const_mul 3).div_const 2).sub_const 1)).add hm₁
  have dq := ((hasDerivAt_id q.2).sub_const (1/2)).sub hm₂
  change deriv (fun s => bandLevelFlux A (s,q.2)) q.1 +
    deriv (fun u => bandTransverseFlux A (q.1,u)) q.2 = 3*q.1
  have dp' := dp.deriv
  have dq' := dq.deriv
  change deriv (fun s => bandLevelFlux A (s,q.2)) q.1 = _ at dp'
  change deriv (fun u => bandTransverseFlux A (q.1,u)) q.2 = _ at dq'
  rw [dp',dq']
  dsimp
  ring

end
end
end ShiftedAuction.Boundary
