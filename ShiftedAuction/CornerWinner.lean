module

public import ShiftedAuction.CornerIntegration
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Winner flux in the curvilinear cells

A fixed opponent gives two quadratic interfaces. Along each such interface,
the two incident vector fields have the same normal flux. The coordinate
change below applies to arbitrary Lipschitz tests via almost-everywhere
differentiability on the *physical* plane.
-/

namespace ShiftedAuction.Boundary

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

theorem hasDerivAt_switchX {t Z : ℝ} (s : ℝ) :
    HasDerivAt (switchX t Z) ((streamSlope t s-3*s/2)/(2*slopeGap t Z)) s := by
  have hslope : HasDerivAt (streamSlope t) (-(3/2)) s := by
    unfold streamSlope
    convert (hasDerivAt_const s (1/t)).add (((hasDerivAt_const s (3:ℝ)).mul
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))).div_const 2) using 1
    · rfl
    · change -(3/2 : ℝ) = 0 + (0*(t-s)+3*(0-1))/2
      ring
  unfold switchX
  convert (((hasDerivAt_id s).mul hslope).sub (hasDerivAt_const s (1:ℝ))).div_const
    (2 * slopeGap t Z) using 1
  · rfl
  · change (streamSlope t s-3*s/2)/(2*slopeGap t Z) =
        (1*streamSlope t s + s*(-(3/2)) - 0)/(2*slopeGap t Z)
    ring

/-- On a graph `x=f(s)`, the signed normal trace in the `x` direction is
`K₁-f'(s)(K₁+K₂)`. The two equalities cancel both interior boundaries. -/
theorem corner_normal_flux {t Z : ℝ} (ht : 0 < t) (htZ : t < Z) (hZ : Z ≤ 1/3)
    (s : ℝ) :
    let k := center s t
    let w := side Z s
    let v := deriv (switchX t Z) s
    0-v*w = k-v*(k+k) ∧
      k-(1-v)*(k+k) = w-(1-v)*w := by
  dsimp only
  rw [(hasDerivAt_switchX s).deriv]
  have hg := (slopeGap_pos ht htZ hZ).ne'
  have hp := (ht.trans htZ).ne'
  have hak : streamSlope t s-3*s/2 = -(2*center s t) := by
    unfold streamSlope center
    field_simp
    ring
  have hw : 2*center s t - side Z s = -(slopeGap t Z) := by
    rw [jump_side_to_center ht.ne' hp]
    unfold slopeGap
    ring
  rw [hak]
  constructor <;> field_simp [hg] <;> nlinarith [congrArg (fun v : ℝ => v * center s t) hw]

/-- Transfer an almost-everywhere planar property to almost every transverse
coordinate at almost every level. At a zero-width slice the implication is
vacuous, just as in the two-dimensional area integral. -/
theorem ae_cellPoint {P : ℝ × ℝ → Prop} (hP : ∀ᵐ q ∂volume, P q) (lo hi : ℝ → ℝ) :
    ∀ᵐ s ∂volume, hi s - lo s ≠ 0 → ∀ᵐ u ∂volume, P (cellPoint lo hi s u) := by
  have hshear : ∀ᵐ w ∂volume, P (levelShear w) := measurePreserving_levelShear.quasiMeasurePreserving.ae hP
  rw [Measure.volume_eq_prod] at hshear
  filter_upwards [Measure.ae_ae_of_ae_prod hshear] with s hs
  intro hw
  have htrans := (measurePreserving_add_left (volume : Measure ℝ) (lo s)).quasiMeasurePreserving
  have hmul := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hw
  exact (htrans.comp hmul).ae hs

def cellSpeed (lo hi : ℝ → ℝ) (s u : ℝ) : ℝ :=
  deriv lo s + (deriv hi s - deriv lo s)*u

def partialX (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ v q (1,0)
def partialY (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ v q (0,1)

private theorem linear_on_pair (T : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ) :
    T (a,b) = a * T (1,0) + b * T (0,1) := by
  rw [show (a,b) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) by
    ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Chain rule including the transverse Jacobian. The first term on the
right differentiates along the level, and the second differentiates along
the curved longitudinal coordinate. -/
theorem cell_flux_at {lo hi : ℝ → ℝ} {v : ℝ × ℝ → ℝ} {s u : ℝ}
    (hlo : DifferentiableAt ℝ lo s) (hhi : DifferentiableAt ℝ hi s)
    (hv : DifferentiableAt ℝ v (cellPoint lo hi s u)) (k₁ k₂ : ℝ) :
    (hi s-lo s) * (k₁ * partialX v (cellPoint lo hi s u) + k₂ * partialY v (cellPoint lo hi s u)) =
      (k₁-cellSpeed lo hi s u*(k₁+k₂)) * deriv (fun r => v (cellPoint lo hi s r)) u +
      ((hi s-lo s)*(k₁+k₂)) * deriv (fun r => v (cellPoint lo hi r u)) s := by
  have hxθ : HasDerivAt (fun r => lo s+(hi s-lo s)*r) (hi s-lo s) u := by
    convert (hasDerivAt_const u (lo s)).add ((hasDerivAt_const u (hi s-lo s)).mul (hasDerivAt_id u)) using 1
    · rfl
    · change _ = 0 + (0*u + (hi s-lo s)*1)
      ring
  have hxs : HasDerivAt (fun r => lo r+(hi r-lo r)*u) (cellSpeed lo hi s u) s := by
    convert hlo.hasDerivAt.add ((hhi.hasDerivAt.sub hlo.hasDerivAt).mul (hasDerivAt_const s u)) using 1
    change _ = deriv lo s + ((deriv hi s-deriv lo s)*u + (hi s-lo s)*0)
    simp [cellSpeed]
  have hθ : HasDerivAt (cellPoint lo hi s) (hi s-lo s,-(hi s-lo s)) u := by
    exact (zero_sub (hi s-lo s)) ▸ HasDerivAt.prodMk hxθ ((hasDerivAt_const u s).sub hxθ)
  have hlevel : HasDerivAt (fun r => cellPoint lo hi r u)
      (cellSpeed lo hi s u,1-cellSpeed lo hi s u) s :=
    HasDerivAt.prodMk hxs ((hasDerivAt_id s).sub hxs)
  have h1 := (hv.hasFDerivAt.comp_hasDerivAt u hθ).deriv
  have h2 := (hv.hasFDerivAt.comp_hasDerivAt s hlevel).deriv
  change deriv (fun r => v (cellPoint lo hi s r)) u = _ at h1
  change deriv (fun r => v (cellPoint lo hi r u)) s = _ at h2
  rw [h1, h2, linear_on_pair _ (hi s-lo s) (-(hi s-lo s)),
    linear_on_pair _ (cellSpeed lo hi s u) (1-cellSpeed lo hi s u)]
  unfold partialX partialY
  ring

/-- Physical flux against the gradient of a test function on a branch whose
two components depend only on the level. -/
def physicalFlux (v : ℝ × ℝ → ℝ) (k₁ k₂ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  k₁ (q.1+q.2) * partialX v q + k₂ (q.1+q.2) * partialY v q

/-- The planar flux of a Lipschitz test in the coordinates of a curved cell.
The chain rule is only used at the a.e. differentiability points of the
original test. -/
theorem integral_cell_flux {a b : ℝ} {lo hi k₁ k₂ : ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    {L : ℝ≥0} (hv : LipschitzWith L v) (hab : a ≤ b)
    (hl : Differentiable ℝ lo) (hh : Differentiable ℝ hi)
    (hle : ∀ s ∈ Ioc a b, lo s ≤ hi s)
    (hint : IntegrableOn (physicalFlux v k₁ k₂) (levelCell a b lo hi)) :
    (∫ q in levelCell a b lo hi, physicalFlux v k₁ k₂ q) =
      ∫ s in a..b, ∫ u in (0:ℝ)..1,
        (k₁ s - cellSpeed lo hi s u*(k₁ s+k₂ s)) * deriv (fun r => v (cellPoint lo hi s r)) u +
        ((hi s-lo s)*(k₁ s+k₂ s)) * deriv (fun r => v (cellPoint lo hi r u)) s := by
  rw [integral_levelCell_unit hab hl.continuous.measurable hh.continuous.measurable hle hint]
  apply intervalIntegral.integral_congr_ae
  have hdif : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ v q := by
    rw [Measure.volume_eq_prod]
    exact hv.ae_differentiableAt
  filter_upwards [ae_cellPoint hdif lo hi] with s hs
  intro _
  try dsimp only
  by_cases hw : hi s-lo s = 0
  · simp [cellPoint, hw]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hs hw] with u hu
  intro _
  try dsimp only
  have hsum : (cellPoint lo hi s u).1 + (cellPoint lo hi s u).2 = s := by
    dsimp [cellPoint]; ring
  unfold physicalFlux
  rw [hsum]
  exact cell_flux_at (hl s) (hh s) hu _ _

end

end

end ShiftedAuction.Boundary
