module

public import ShiftedAuction.CornerRectangle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Flux of one branch of the clipped field

The width of a level segment may vanish at either endpoint. Pulling back
both flux components avoids any division by this width.
-/

namespace ShiftedAuction.Boundary

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

theorem physicalFlux_integrable_compact {v : ℝ × ℝ → ℝ} {k₁ k₂ : ℝ → ℝ}
    {L : ℝ≥0} (hv : LipschitzWith L v) (hk₁ : Continuous k₁) (hk₂ : Continuous k₂)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) : IntegrableOn (physicalFlux v k₁ k₂) C := by
  let g := fun q : ℝ × ℝ => (‖k₁ (q.1+q.2)‖ + ‖k₂ (q.1+q.2)‖) * (L:ℝ)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hm : Measurable (physicalFlux v k₁ k₂) := by unfold physicalFlux partialX partialY; fun_prop
  apply Integrable.mono (hg.continuousOn.integrableOn_compact hC (μ := volume))
    hm.aestronglyMeasurable
  filter_upwards with q
  have h'op := norm_fderiv_le_of_lipschitz ℝ (x₀ := q) hv
  have h₁ : ‖partialX v q‖ ≤ L := by
    have h := (fderiv ℝ v q).le_opNorm ((1,0) : ℝ × ℝ)
    simpa [partialX, Prod.norm_def] using h.trans
      (mul_le_mul_of_nonneg_right h'op (norm_nonneg _))
  have h₂ : ‖partialY v q‖ ≤ L := by
    have h := (fderiv ℝ v q).le_opNorm ((0,1) : ℝ × ℝ)
    simpa [partialY, Prod.norm_def] using h.trans
      (mul_le_mul_of_nonneg_right h'op (norm_nonneg _))
  unfold physicalFlux
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  have hn : 0 ≤ g q := by dsimp [g]; positivity
  rw [Real.norm_of_nonneg hn]
  dsimp [g]
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

/-- Integrated normal component along a level segment. -/
def cellLevelEdge (v : ℝ × ℝ → ℝ) (lo hi k₁ k₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, ((hi s-lo s)*(k₁ s+k₂ s)) * v (cellPoint lo hi s u)

/-- Signed component normal to the graph of the first coordinate. -/
def cellGraphEdge (v : ℝ × ℝ → ℝ) (f k₁ k₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (k₁ s - deriv f s * (k₁ s+k₂ s)) * v (f s,s-f s)

/-- Green's identity on one physical cell between two quadratic graphs,
valid for arbitrary Lipschitz tests. It also applies to other smooth graphs
and any level-dependent field whose component sum has constant slope. -/
theorem cell_flux_boundary_density {a b : ℝ} {δ lo hi k₁ k₂ : ℝ → ℝ}
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) (hab : a ≤ b)
    (hl : ContDiff ℝ 2 lo) (hh : ContDiff ℝ 2 hi) (hk₁ : ContDiff ℝ 1 k₁)
    (hk₂ : ContDiff ℝ 1 k₂) (hd : Continuous δ) (hsum : ∀ s, HasDerivAt (fun t => k₁ t+k₂ t) (δ s) s)
    (hle : ∀ s ∈ Ioc a b, lo s ≤ hi s)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hsub : levelCell a b lo hi ⊆ C) :
    (∫ q in levelCell a b lo hi, physicalFlux v k₁ k₂ q) =
      cellLevelEdge v lo hi k₁ k₂ b - cellLevelEdge v lo hi k₁ k₂ a +
      (∫ s in a..b, cellGraphEdge v hi k₁ k₂ s - cellGraphEdge v lo k₁ k₂ s) -
      ∫ q in levelCell a b lo hi, δ (q.1+q.2)*v q := by
  let W := fun q : ℝ × ℝ => cellPoint lo hi q.1 q.2
  let V := v ∘ W
  let P := fun q : ℝ × ℝ => (hi q.1-lo q.1)*(k₁ q.1+k₂ q.1)
  let Q := fun q : ℝ × ℝ => k₁ q.1 - cellSpeed lo hi q.1 q.2*(k₁ q.1+k₂ q.1)
  let D₁ := fun q : ℝ × ℝ => (deriv hi q.1-deriv lo q.1)*(k₁ q.1+k₂ q.1) + (hi q.1-lo q.1)*δ q.1
  let D₂ := fun q : ℝ × ℝ => -((deriv hi q.1-deriv lo q.1)*(k₁ q.1+k₂ q.1))
  have hld : ContDiff ℝ 1 (deriv lo) := hl.deriv'
  have hhd : ContDiff ℝ 1 (deriv hi) := hh.deriv'
  have hl' : ContDiff ℝ 1 lo := hl.of_le (by decide)
  have hh' : ContDiff ℝ 1 hi := hh.of_le (by decide)
  have hW : ContDiff ℝ 1 W := by dsimp [W, cellPoint]; fun_prop
  have hV : LocallyLipschitz V := hv.locallyLipschitz.comp hW.locallyLipschitz
  have hP : ContDiff ℝ 1 P := by dsimp [P]; fun_prop
  have hQ : ContDiff ℝ 1 Q := by dsimp [Q, cellSpeed]; fun_prop
  have hD₁ : Continuous D₁ := by dsimp [D₁]; fun_prop
  have hD₂ : Continuous D₂ := by dsimp [D₂]; fun_prop
  have h₁ (u s : ℝ) : deriv (fun t => P (t,u)) s = D₁ (s,u) :=
    (((hh'.differentiable (by decide) s).hasDerivAt.sub
      (hl'.differentiable (by decide) s).hasDerivAt).mul (hsum s)).deriv
  have h₂ (s u : ℝ) : deriv (fun t => Q (s,t)) u = D₂ (s,u) := by
    let e := (hasDerivAt_const u (k₁ s)).sub
      (((hasDerivAt_const u (deriv lo s)).add
        ((hasDerivAt_const u (deriv hi s-deriv lo s)).mul (hasDerivAt_id u))).mul
        (hasDerivAt_const u (k₁ s+k₂ s)))
    have d := e.deriv
    change deriv (fun r => Q (s,r)) u = _ at d
    rw [d]
    simp [D₂]
  have hbound := rectangle_flux hab (show (0:ℝ) ≤ 1 by norm_num) hV hP hQ hD₁ hD₂
    (fun u _ s _ => h₁ u s) (fun s _ u _ => h₂ s u)
  have hvint : IntegrableOn (fun q : ℝ × ℝ => δ (q.1+q.2)*v q) (levelCell a b lo hi) :=
    (((hd.comp (continuous_fst.add continuous_snd)).mul hv.continuous).continuousOn.integrableOn_compact
        hC (μ := volume)).mono_set hsub
  have hphys := (physicalFlux_integrable_compact hv hk₁.continuous hk₂.continuous hC).mono_set hsub
  rw [integral_cell_flux hv hab (hl'.differentiable (by decide)) (hh'.differentiable (by decide)) hle hphys]
  have hrev (s u : ℝ) :
      Q (s,u)*deriv (fun t => V (s,t)) u + P (s,u)*deriv (fun t => V (t,u)) s =
      P (s,u)*deriv (fun t => V (t,u)) s + Q (s,u)*deriv (fun t => V (s,t)) u := add_comm _ _
  change (∫ s in a..b, ∫ u in (0:ℝ)..1, Q (s,u)*deriv (fun t => V (s,t)) u +
    P (s,u)*deriv (fun t => V (t,u)) s) = _
  simp_rw [hrev]
  rw [hbound]
  have hout (s : ℝ) : Continuous (fun u : ℝ => P (s,u)*V (s,u)) := by
    exact (hP.continuous.mul hV.continuous).comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_sub ((hout b).intervalIntegrable _ _) ((hout a).intervalIntegrable _ _)]
  change cellLevelEdge v lo hi k₁ k₂ b - cellLevelEdge v lo hi k₁ k₂ a + _ - _ = _
  congr 1
  · congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [Q,V,W,cellPoint,cellSpeed,cellGraphEdge]
    simp
  · rw [integral_levelCell_unit hab hl.continuous.measurable hh.continuous.measurable hle hvint]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [D₁,D₂,V,W,Function.comp_apply]
    rw [show (deriv hi s-deriv lo s)*(k₁ s+k₂ s)+(hi s-lo s)*δ s+
        -((deriv hi s-deriv lo s)*(k₁ s+k₂ s)) = (hi s-lo s)*δ s by ring]
    have level (u : ℝ) : (cellPoint lo hi s u).1+(cellPoint lo hi s u).2=s := by simp [cellPoint]
    simp only [level,intervalIntegral.integral_const_mul]
    ring

theorem cell_flux_boundary {a b δ : ℝ} {lo hi k₁ k₂ : ℝ → ℝ}
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) (hab : a ≤ b)
    (hl : ContDiff ℝ 2 lo) (hh : ContDiff ℝ 2 hi) (hk₁ : ContDiff ℝ 1 k₁)
    (hk₂ : ContDiff ℝ 1 k₂) (hsum : ∀ s, HasDerivAt (fun t => k₁ t+k₂ t) δ s)
    (hle : ∀ s ∈ Ioc a b, lo s ≤ hi s)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hsub : levelCell a b lo hi ⊆ C) :
    (∫ q in levelCell a b lo hi,physicalFlux v k₁ k₂ q) =
      cellLevelEdge v lo hi k₁ k₂ b-cellLevelEdge v lo hi k₁ k₂ a+
      (∫ s in a..b,cellGraphEdge v hi k₁ k₂ s-cellGraphEdge v lo k₁ k₂ s)-
      δ*∫ q in levelCell a b lo hi,v q := by
  simpa only [integral_const_mul] using
    cell_flux_boundary_density hv hab hl hh hk₁ hk₂ (δ := fun _ => δ) continuous_const hsum hle hC hsub

end
end
end ShiftedAuction.Boundary
