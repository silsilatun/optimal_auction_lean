module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Level segments and boundary terms in the reserve corner

Interval integrals on a level use the unit parameter on the segment from
`(0,z)` to `(z,0)`. Thus a jump in the sum of the two components of the field
is weighted by `z`, while the average of a test function itself has unit mass.
-/

namespace ShiftedAuction.Boundary

@[expose] public section

open MeasureTheory Set

noncomputable section

/-- Average on the segment of total value `z`, parametrized with unit mass. -/
def levelAverage (φ : ℝ × ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, φ (t * z, (1 - t) * z)

theorem continuous_levelAverage {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (levelAverage φ) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun zt : ℝ × ℝ => φ (zt.2 * zt.1, (1 - zt.2) * zt.1))
  exact hφ.comp (by fun_prop)

theorem levelAverage_nonneg {φ : ℝ × ℝ → ℝ} (hm : Monotone φ) (hzero : φ (0,0) = 0)
    {z : ℝ} (hz : 0 ≤ z) : 0 ≤ levelAverage φ z := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  rw [← hzero]
  exact hm ⟨mul_nonneg ht.1 hz, mul_nonneg (sub_nonneg.mpr ht.2) hz⟩

@[simp] theorem levelAverage_const (c z : ℝ) : levelAverage (fun _ => c) z = c := by
  simp [levelAverage, intervalIntegral.integral_const]

theorem levelAverage_sub_const {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (k z : ℝ) :
    levelAverage (fun x => φ x - k) z = levelAverage φ z - k := by
  unfold levelAverage
  have hc : Continuous (fun t : ℝ => φ (t * z, (1-t)*z)) := hφ.comp (by fun_prop)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
  simp

/-- A convex function on a level is bounded in mean by its two axis values. -/
theorem levelAverage_le_chord {φ : ℝ × ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hcont : Continuous φ) (z : ℝ) :
    levelAverage φ z ≤ (φ (z, 0) + φ (0, z)) / 2 := by
  let a := φ (z, 0)
  let b := φ (0, z)
  have hcurve : Continuous (fun t : ℝ => φ (t * z, (1 - t) * z)) :=
    hcont.comp (by fun_prop)
  have hline : Continuous (fun t : ℝ => t * a + (1 - t) * b) := by fun_prop
  calc
    levelAverage φ z ≤ ∫ t in (0 : ℝ)..1, (t * a + (1 - t) * b) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (hcurve.intervalIntegrable _ _) (hline.intervalIntegrable _ _)
      intro t ht
      have h := hφ.2 (x := (z, 0)) (y := (0, z)) (mem_univ _) (mem_univ _)
        ht.1 (sub_nonneg.mpr ht.2) (show t + (1 - t) = 1 by ring)
      change φ (t * z + (1 - t) * 0, t * 0 + (1 - t) * z) ≤
        t * φ (z, 0) + (1 - t) * φ (0, z) at h
      simpa [a, b] using h
    _ = (a + b) / 2 := by
      rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => x) intervalIntegrable_const
          (continuous_id.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
      simp
      ring

/-- The signed density left on either axis after the convex chord estimate. -/
theorem axisTail (d b s : ℝ) :
    (∫ z in b..s, d * (s / 2 - z)) = -(d * b * (s - b)) / 2 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun _ : ℝ => s/2) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- A nonnegative increasing axis restriction integrates nonpositively against
the signed density on any upper interval. Comparing with the value at the
change of sign avoids introducing derivatives of the test function. -/
theorem axisTest_nonpos {d p s : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p) (hps : p ≤ s)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Icc p s)) (hpval : 0 ≤ g p)
    (hcont : ContinuousOn g (Icc p s)) :
    (∫ z in p..s, d * (s / 2 - z) * g z) ≤ 0 := by
  let r := max p (s / 2)
  have hr : r ∈ Icc p s := ⟨le_max_left _ _, max_le hps (by linarith)⟩
  have hgr : 0 ≤ g r := hpval.trans (hg ⟨le_rfl, hps⟩ hr hr.1)
  have hlin : Continuous (fun z : ℝ => d * (s / 2 - z)) := by fun_prop
  have hgc : ContinuousOn g (uIcc p s) := by simpa [uIcc_of_le hps] using hcont
  calc
    _ ≤ ∫ z in p..s, d * (s / 2 - z) * g r := by
      apply intervalIntegral.integral_mono_on hps
        ((hlin.continuousOn.mul hgc).intervalIntegrable)
        ((hlin.mul continuous_const).intervalIntegrable _ _)
      intro z hz
      by_cases h : z ≤ s / 2
      · exact mul_le_mul_of_nonneg_left
          (hg hz hr (h.trans (le_max_right _ _))) (mul_nonneg hd (sub_nonneg.mpr h))
      · exact mul_le_mul_of_nonpos_left
          (hg hr hz (max_le hz.1 (le_of_not_ge h))) (mul_nonpos_of_nonneg_of_nonpos hd (by linarith))
    _ = (-(d * p * (s - p)) / 2) * g r := by
      rw [intervalIntegral.integral_mul_const, axisTail]
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by
      have := mul_nonneg (mul_nonneg hd hp) (sub_nonneg.mpr hps)
      linarith) hgr

/-- The common component on the central branch at winner level `s` and
loser level `z`. The ambient divergence is three. -/
def center (s z : ℝ) : ℝ := -(1 / (2*z)) + 3 * (s/2 - z/4)

/-- Weight of the uniform level measure above the switch. -/
def density (z : ℝ) : ℝ := 1/z - 9*z/2

theorem density_nonneg {z : ℝ} (hz : 0 < z) (hsmall : z ≤ 1/3) :
    0 ≤ density z := by
  have hsquare := mul_self_le_mul_self hz.le hsmall
  unfold density
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hz).2
  nlinarith

theorem center_add_half_density {s z : ℝ} (hz : z ≠ 0) :
    center s z + density z / 2 = 3 * (s/2 - z) := by
  unfold center density
  field_simp
  ring

/-- The atom at the change from a side to the central branch is nonpositive. -/
theorem switchJump_nonpos {p Z : ℝ} (hp : 0 < p) (hpZ : p ≤ Z) (hZ : Z ≤ 1/3) :
    (Z-p) * (-(1/(p*Z)) + 3/2) ≤ 0 := by
  have hZpos := hp.trans_le hpZ
  have hsquare := mul_self_le_mul_self hZpos.le hZ
  have hprod := mul_le_mul_of_nonneg_right hpZ hZpos.le
  have h : (3/2 : ℝ) ≤ 1 / (p*Z) := by
    apply (le_div_iff₀ (mul_pos hp hZpos)).2
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpZ) (by linarith)

/-- The contribution from levels above the switch, including both axis
densities, is nonpositive for any normalized, increasing convex test. -/
theorem aboveSwitch_nonpos {p s : ℝ} (hp : 0 < p) (hps : p ≤ s) (hs : s ≤ 1/3)
    {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) (hconv : ConvexOn ℝ univ φ)
    (hmono : Monotone φ) (hzero : φ (0,0) = 0) :
    (∫ z in p..s, center s z * (φ (z,0) + φ (0,z)) + density z * levelAverage φ z) ≤ 0 := by
  let g := fun z : ℝ => φ (z,0) + φ (0,z)
  have hg : Continuous g := (hc.comp (by fun_prop)).add (hc.comp (by fun_prop))
  have zero_le_g : 0 ≤ g p := by
    have hx := hmono (show ((0,0) : ℝ × ℝ) ≤ (p,0) from ⟨hp.le, le_rfl⟩)
    have hy := hmono (show ((0,0) : ℝ × ℝ) ≤ (0,p) from ⟨le_rfl, hp.le⟩)
    simpa [g, hzero] using add_le_add hx hy
  have hm : MonotoneOn g (Icc p s) := by
    intro x hx y hy hxy
    exact add_le_add (hmono (show (x,0) ≤ ((y,0) : ℝ × ℝ) from ⟨hxy, le_rfl⟩))
      (hmono (show (0,x) ≤ ((0,y) : ℝ × ℝ) from ⟨le_rfl, hxy⟩))
  have hzc : ∀ z ∈ Icc p s, z ≠ 0 := fun z hz => (hp.trans_le hz.1).ne'
  have hcc : ContinuousOn (center s) (Icc p s) := by
    unfold center
    have h2 : ∀ z ∈ Icc p s, 2*z ≠ 0 := fun z hz => mul_ne_zero (by norm_num) (hzc z hz)
    fun_prop (disch := assumption)
  have hdc : ContinuousOn density (Icc p s) := by
    unfold density
    fun_prop (disch := aesop)
  calc
    _ ≤ ∫ z in p..s, 3 * (s/2-z) * g z := by
      apply intervalIntegral.integral_mono_on hps
        (((hcc.mul hg.continuousOn).add (hdc.mul (continuous_levelAverage hc).continuousOn)).intervalIntegrable_of_Icc hps)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro z hz
      have hden := density_nonneg (hp.trans_le hz.1) (hz.2.trans hs)
      have hle := mul_le_mul_of_nonneg_left (levelAverage_le_chord hconv hc z) hden
      have hbal := center_add_half_density (s := s) (hzc z hz)
      change center s z * g z + density z * levelAverage φ z ≤ 3 * (s/2-z) * g z
      change density z * levelAverage φ z ≤ density z * (g z / 2) at hle
      nlinarith [congrArg (fun w : ℝ => w * g z) hbal]
    _ ≤ 0 := axisTest_nonpos (by norm_num) hp.le hps hm zero_le_g hg.continuousOn

/-- Action of the corner loser measure. Below the level `p` the field has
constant components `a,b`. Above it both components equal `center s z`.
The jump uses its right trace minus its left trace. -/
def cornerLoserAction (s p a b : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  φ (0,0) +
    (∫ z in (0 : ℝ)..p, a * φ (0,z) + b * φ (z,0) - 3*z * levelAverage φ z) +
    p * (2 * center s p - a - b) * levelAverage φ p +
    ∫ z in p..s, center s z * (φ (z,0) + φ (0,z)) + density z * levelAverage φ z

theorem cornerLoserAction_one {s p : ℝ} (hp : 0 < p) (hps : p ≤ s) (a b : ℝ) :
    cornerLoserAction s p a b (fun _ => 1) = 0 := by
  simp only [cornerLoserAction, levelAverage_const, mul_one]
  have hI : (∫ z in (0 : ℝ)..p, a + b - 3*z) = (a+b)*p - 3*p^2/2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => a+b) (g := fun z : ℝ => 3*z) intervalIntegrable_const
      ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hII : (∫ z in p..s, center s z * (1 + 1) + density z) =
      -(6*p*(s-p))/2 := by
    rw [← axisTail 6 p s]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hps] at hz
    linarith [center_add_half_density (s := s) (hp.trans_le hz.1).ne']
  rw [hI, hII]
  unfold center
  field_simp
  ring

/-- The signed corner measure evaluated on a normalized increasing convex
test is nonpositive. The three sign conditions are exactly the two component
signs below the switch and the sign of its jump. -/
theorem cornerLoserAction_nonpos_of_zero {s p a b : ℝ} (hp : 0 < p)
    (hps : p ≤ s) (hs : s ≤ 1/3) (ha : a ≤ 0) (hb : b ≤ 0)
    (hjump : 2 * center s p - a - b ≤ 0) {φ : ℝ × ℝ → ℝ}
    (hc : Continuous φ) (hconv : ConvexOn ℝ univ φ) (hm : Monotone φ)
    (hzero : φ (0,0) = 0) :
    cornerLoserAction s p a b φ ≤ 0 := by
  have hlow : (∫ z in (0 : ℝ)..p, a * φ (0,z) + b * φ (z,0) - 3*z * levelAverage φ z) ≤ 0 := by
    have hneg : 0 ≤ ∫ z in (0 : ℝ)..p,
        -(a * φ (0,z) + b * φ (z,0) - 3*z * levelAverage φ z) := by
      apply intervalIntegral.integral_nonneg hp.le
      intro z hz
      have hx := hm (show ((0,0) : ℝ × ℝ) ≤ (z,0) from ⟨hz.1, le_rfl⟩)
      have hy := hm (show ((0,0) : ℝ × ℝ) ≤ (0,z) from ⟨le_rfl, hz.1⟩)
      rw [hzero] at hx hy
      have hA := mul_nonpos_of_nonpos_of_nonneg ha hy
      have hB := mul_nonpos_of_nonpos_of_nonneg hb hx
      have hD := mul_nonneg (show 0 ≤ 3*z by linarith [hz.1]) (levelAverage_nonneg hm hzero hz.1)
      linarith
    rwa [intervalIntegral.integral_neg, neg_nonneg] at hneg
  have hatom := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hp.le hjump) (levelAverage_nonneg hm hzero hp.le)
  have hhigh := aboveSwitch_nonpos hp hps hs hc hconv hm hzero
  unfold cornerLoserAction
  rw [hzero]
  linarith

private def lowerDensityAction (a b : ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ) : ℝ :=
  a * φ (0,z) + b * φ (z,0) - 3*z * levelAverage φ z

private def upperDensityAction (s : ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ) : ℝ :=
  center s z * (φ (z,0) + φ (0,z)) + density z * levelAverage φ z

private theorem lowerDensity_cont {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) (a b : ℝ) :
    Continuous (lowerDensityAction a b φ) := by
  unfold lowerDensityAction
  have := continuous_levelAverage hc
  fun_prop

private theorem upperDensity_cont {φ : ℝ × ℝ → ℝ} (hc : Continuous φ)
    {p s : ℝ} (hp : 0 < p) (hps : p ≤ s) :
    ContinuousOn (upperDensityAction s φ) (uIcc p s) := by
  rw [uIcc_of_le hps]
  unfold upperDensityAction center density
  have hz : ∀ z ∈ Icc p s, z ≠ 0 := fun z h => (hp.trans_le h.1).ne'
  have hz2 : ∀ z ∈ Icc p s, 2*z ≠ 0 := fun z h => mul_ne_zero (by norm_num) (hz z h)
  have := continuous_levelAverage hc
  fun_prop (disch := assumption)

/-- Subtracting a constant only changes the action by that constant times the
total mass, which vanishes. -/
theorem cornerLoserAction_sub_const {s p : ℝ} (hp : 0 < p) (hps : p ≤ s) (a b : ℝ)
    {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) (k : ℝ) :
    cornerLoserAction s p a b (fun x => φ x - k) = cornerLoserAction s p a b φ := by
  let ψ := fun x => φ x - k
  let one := fun _ : ℝ × ℝ => (1 : ℝ)
  let L := lowerDensityAction a b
  let H := upperDensityAction s
  let j := p * (2 * center s p - a - b)
  have hL : L ψ = fun z => L φ z - k * L one z := by
    funext z
    dsimp [L, lowerDensityAction, ψ, one]
    rw [levelAverage_sub_const hc, levelAverage_const]
    ring
  have hH : H ψ = fun z => H φ z - k * H one z := by
    funext z
    dsimp [H, upperDensityAction, ψ, one]
    rw [levelAverage_sub_const hc, levelAverage_const]
    ring
  have hL1 : Continuous (L one) := lowerDensity_cont continuous_const _ _
  have hH1 : ContinuousOn (H one) (uIcc p s) := upperDensity_cont continuous_const hp hps
  have hLφ : Continuous (L φ) := lowerDensity_cont hc _ _
  have hHφ : ContinuousOn (H φ) (uIcc p s) := upperDensity_cont hc hp hps
  have h1 := cornerLoserAction_one hp hps a b
  change 1 + (∫ z in (0 : ℝ)..p, L one z) + j * levelAverage one p +
    (∫ z in p..s, H one z) = 0 at h1
  have h1avg : levelAverage one p = 1 := levelAverage_const 1 p
  rw [h1avg, mul_one] at h1
  change ψ (0,0) + (∫ z in (0 : ℝ)..p, L ψ z) + j * levelAverage ψ p + (∫ z in p..s, H ψ z) =
    φ (0,0) + (∫ z in (0 : ℝ)..p, L φ z) + j * levelAverage φ p + (∫ z in p..s, H φ z)
  rw [hL, hH]
  dsimp only [ψ]
  rw [levelAverage_sub_const hc,
    intervalIntegral.integral_sub (f := L φ) (g := fun z => k * L one z)
      (hLφ.intervalIntegrable _ _) ((continuous_const.mul hL1).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := H φ) (g := fun z => k * H one z)
      hHφ.intervalIntegrable ((continuousOn_const.mul hH1).intervalIntegrable),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  nlinarith [congrArg (fun x : ℝ => k*x) h1]

theorem cornerLoserAction_nonpos {s p a b : ℝ} (hp : 0 < p)
    (hps : p ≤ s) (hs : s ≤ 1/3) (ha : a ≤ 0) (hb : b ≤ 0)
    (hjump : 2 * center s p - a - b ≤ 0) {φ : ℝ × ℝ → ℝ}
    (hc : Continuous φ) (hconv : ConvexOn ℝ univ φ) (hm : Monotone φ) :
    cornerLoserAction s p a b φ ≤ 0 := by
  rw [← cornerLoserAction_sub_const hp hps a b hc (φ (0,0))]
  apply cornerLoserAction_nonpos_of_zero hp hps hs ha hb hjump
  · exact hc.sub continuous_const
  · simpa only [sub_eq_add_neg, Pi.add_def] using hconv.add_const (-(φ (0,0)))
  · exact fun x y h => sub_le_sub_right (hm h) _
  · simp

/-- Integration by parts on adjacent intervals, retaining the jump of the
coefficient at the joining point. The test function has a common trace there. -/
theorem splitIntegrationByParts {a p b : ℝ} {v left right : ℝ → ℝ}
    (hvl : AbsolutelyContinuousOnInterval v a p)
    (hvr : AbsolutelyContinuousOnInterval v p b)
    (hl : AbsolutelyContinuousOnInterval left a p)
    (hr : AbsolutelyContinuousOnInterval right p b) :
    (∫ x in a..p, left x * deriv v x) + (∫ x in p..b, right x * deriv v x) =
      right b * v b - left a * v a - (right p - left p) * v p -
        (∫ x in a..p, deriv left x * v x) - (∫ x in p..b, deriv right x * v x) := by
  rw [hl.integral_mul_deriv_eq_deriv_mul hvl, hr.integral_mul_deriv_eq_deriv_mul hvr]
  ring

/-- If the coefficient is the integrated flux `z * O(z)`, its interface
contribution has weight `p * (O_right(p) - O_left(p))`. -/
theorem levelJumpIntegrationByParts {a p b : ℝ} {v left right : ℝ → ℝ}
    (hvl : AbsolutelyContinuousOnInterval v a p)
    (hvr : AbsolutelyContinuousOnInterval v p b)
    (hl : AbsolutelyContinuousOnInterval (fun z => z * left z) a p)
    (hr : AbsolutelyContinuousOnInterval (fun z => z * right z) p b) :
    (∫ z in a..p, (z * left z) * deriv v z) +
        (∫ z in p..b, (z * right z) * deriv v z) =
      b * right b * v b - a * left a * v a - p * (right p - left p) * v p -
        (∫ z in a..p, deriv (fun x => x * left x) z * v z) -
        (∫ z in p..b, deriv (fun x => x * right x) z * v z) := by
  rw [splitIntegrationByParts hvl hvr hl hr]
  ring

/-- The trapezoid `t ≤ x+y ≤ Z` has vertical section from `max 0 (t-x)`
to `Z-x`. For a vertical field depending only on `x`, this is its boundary
identity for any absolutely continuous vertical slice of the test. In
particular the field can jump across vertical interfaces. -/
theorem trapezoidVerticalFlux {t Z : ℝ} (w : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (hv : ∀ x ∈ uIcc 0 Z, AbsolutelyContinuousOnInterval (v x) (max 0 (t-x)) (Z-x)) :
    (∫ x in (0 : ℝ)..Z, ∫ y in (max 0 (t-x))..(Z-x), -w x * deriv (v x) y) =
      ∫ x in (0 : ℝ)..Z, w x * (v x (max 0 (t-x)) - v x (Z-x)) := by
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [intervalIntegral.integral_const_mul, (hv x hx).integral_deriv_eq_sub]
  ring

/-- Integrate a single normal component on rectangular slices. The derivative
of the flux is continuous; the test need only be absolutely continuous along
the direction being integrated. -/
theorem rectangleComponentIBP {a b c d : ℝ} {v P D : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hP : Continuous P) (hD : Continuous D)
    (htest : ∀ y ∈ uIcc c d, AbsolutelyContinuousOnInterval (fun x => v (x,y)) a b)
    (hcoef : ∀ y ∈ uIcc c d, AbsolutelyContinuousOnInterval (fun x => P (x,y)) a b)
    (hder : ∀ y ∈ uIcc c d, ∀ x ∈ uIcc a b, deriv (fun t => P (t,y)) x = D (x,y)) :
    (∫ y in c..d, ∫ x in a..b, P (x,y) * deriv (fun t => v (t,y)) x) =
      (∫ y in c..d, P (b,y) * v (b,y) - P (a,y) * v (a,y)) -
      ∫ y in c..d, ∫ x in a..b, D (x,y) * v (x,y) := by
  have hedge : Continuous (fun y : ℝ => P (b,y) * v (b,y) - P (a,y) * v (a,y)) := by fun_prop
  have hint : Continuous (fun y : ℝ => ∫ x in a..b, D (x,y) * v (x,y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (hD.mul hv).comp continuous_swap
  rw [← intervalIntegral.integral_sub (hedge.intervalIntegrable _ _) (hint.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [(hcoef y hy).integral_mul_deriv_eq_deriv_mul (htest y hy)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [hder y hy x hx]

/-- Green's identity on a rectangular parameter cell. Taking `P = ∂y A` and
`Q = ∂x A`, `D` is the common mixed partial of a smooth branch of the stream.
This formulation permits an arbitrary continuous test with absolutely
continuous axis slices, including a Lipschitz test with interior kinks. -/
theorem greenRectangle {a b c d : ℝ} {v P Q D : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hP : Continuous P) (hQ : Continuous Q) (hD : Continuous D)
    (hvx : ∀ y ∈ uIcc c d, AbsolutelyContinuousOnInterval (fun x => v (x,y)) a b)
    (hvy : ∀ x ∈ uIcc a b, AbsolutelyContinuousOnInterval (fun y => v (x,y)) c d)
    (hPx : ∀ y ∈ uIcc c d, AbsolutelyContinuousOnInterval (fun x => P (x,y)) a b)
    (hQy : ∀ x ∈ uIcc a b, AbsolutelyContinuousOnInterval (fun y => Q (x,y)) c d)
    (hDx : ∀ y ∈ uIcc c d, ∀ x ∈ uIcc a b, deriv (fun t => P (t,y)) x = D (x,y))
    (hDy : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, deriv (fun t => Q (x,t)) y = D (x,y)) :
    (∫ y in c..d, ∫ x in a..b, P (x,y) * deriv (fun t => v (t,y)) x) -
      (∫ x in a..b, ∫ y in c..d, Q (x,y) * deriv (fun t => v (x,t)) y) =
      (∫ y in c..d, P (b,y) * v (b,y) - P (a,y) * v (a,y)) -
        ∫ x in a..b, Q (x,d) * v (x,d) - Q (x,c) * v (x,c) := by
  have h1 := rectangleComponentIBP hv hP hD hvx hPx hDx
  have h2 := rectangleComponentIBP (v := v ∘ Prod.swap) (P := Q ∘ Prod.swap) (D := D ∘ Prod.swap)
    (hv.comp continuous_swap) (hQ.comp continuous_swap) (hD.comp continuous_swap) hvy hQy hDy
  simp only [Function.comp_apply, Prod.swap_prod_mk] at h2
  have hs : (∫ x in a..b, ∫ y in c..d, D (x,y) * v (x,y)) =
      ∫ y in c..d, ∫ x in a..b, D (x,y) * v (x,y) := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    have h : IntegrableOn (fun t : ℝ × ℝ => D t * v t) (uIcc a b ×ˢ uIcc c d) :=
      (hD.mul hv).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    exact h.mono_set (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [h1, h2, hs]
  ring

/-- The slope used in the three branches of the stream. -/
def streamSlope (r s : ℝ) : ℝ := 1/r + 3*(r-s)/2

/-- Difference of the two slopes, independent of the winner level `s`. -/
def slopeGap (t Z : ℝ) : ℝ := (Z-t) * (1/(t*Z) - 3/2)

theorem streamSlope_sub {t Z : ℝ} (ht : t ≠ 0) (hZ : Z ≠ 0) (s : ℝ) :
    streamSlope t s - streamSlope Z s = slopeGap t Z := by
  unfold streamSlope slopeGap
  field_simp
  ring

private theorem reciprocal_pos_on_corner {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxb : x ≤ 1/3) (hyb : y ≤ 1/3) :
    3/2 < 1/(x*y) := by
  have hbound : x*y ≤ (1/3 : ℝ)*(1/3) :=
    mul_le_mul hxb hyb hy.le (by norm_num)
  apply (lt_div_iff₀ (mul_pos hx hy)).2
  nlinarith

theorem slopeGap_pos {t Z : ℝ} (ht : 0 < t) (htZ : t < Z) (hZ : Z ≤ 1/3) :
    0 < slopeGap t Z := by
  apply mul_pos (sub_pos.mpr htZ)
  exact sub_pos.mpr (reciprocal_pos_on_corner ht (ht.trans htZ) (htZ.le.trans hZ) hZ)

/-- On a level of total value `s` the three regions are cut at `switchX`
and its reflection `s - switchX`. For fixed `t,Z` this is quadratic in `s`. -/
def switchX (t Z s : ℝ) : ℝ := (s * streamSlope t s - 1) / (2 * slopeGap t Z)

def lowerStream (Z s x : ℝ) : ℝ := x * streamSlope Z s
def upperStream (Z s x : ℝ) : ℝ := 1 - (s-x) * streamSlope Z s
def centralStream (t s x : ℝ) : ℝ := 1/2 + (2*x-s) * streamSlope t s/2
def clippedStream (t Z s x : ℝ) : ℝ := min (upperStream Z s x)
  (max (lowerStream Z s x) (centralStream t s x))

private theorem scaledSwitch {t Z : ℝ} (hgap : slopeGap t Z ≠ 0) (s : ℝ) :
    2 * slopeGap t Z * switchX t Z s = s * streamSlope t s - 1 := by
  unfold switchX
  field_simp

theorem switchX_bounds {t Z s : ℝ} (ht : 0 < t) (htZ : t < Z) (hZ : Z ≤ 1/3)
    (hts : t ≤ s) (hsZ : s ≤ Z) :
    0 ≤ switchX t Z s ∧ switchX t Z s ≤ s/2 := by
  have hgap := slopeGap_pos ht htZ hZ
  have hZpos := ht.trans htZ
  have hspos := ht.trans_le hts
  have htslope : s*streamSlope t s-1 = (s-t)*(1/t-3*s/2) := by
    unfold streamSlope
    field_simp
    ring
  have hZslope : 1-s*streamSlope Z s = (Z-s)*(1/Z-3*s/2) := by
    unfold streamSlope
    field_simp
    ring
  have hbnd (r : ℝ) (hr : 0 < r) (hrZ : r ≤ Z) : 0 ≤ 1/r - 3*s/2 := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hr).2
    have bound : s*r ≤ (1/3 : ℝ)*(1/3) :=
      mul_le_mul (hsZ.trans hZ) (hrZ.trans hZ) hr.le (by norm_num)
    nlinarith
  have hleft := mul_nonneg (sub_nonneg.mpr hts) (hbnd t ht htZ.le)
  have hright := mul_nonneg (sub_nonneg.mpr hsZ) (hbnd Z hZpos le_rfl)
  have hslope := streamSlope_sub ht.ne' hZpos.ne' s
  constructor
  · apply div_nonneg (by linarith) (by positivity)
  · unfold switchX
    apply (div_le_iff₀ (by positivity : 0 < 2 * slopeGap t Z)).2
    nlinarith [congrArg (fun v : ℝ => s*v) hslope]

/-- The piecewise stream on the full trapezoid with its two explicit interfaces.
At equality either branch gives the same trace. -/
theorem clippedStream_regions {t Z s : ℝ} (ht : 0 < t) (htZ : t < Z) (hZ : Z ≤ 1/3)
    (hts : t ≤ s) (hsZ : s ≤ Z) (x : ℝ) :
    (x ≤ switchX t Z s → clippedStream t Z s x = lowerStream Z s x) ∧
    (switchX t Z s ≤ x → x ≤ s - switchX t Z s →
      clippedStream t Z s x = centralStream t s x) ∧
    (s - switchX t Z s ≤ x → clippedStream t Z s x = upperStream Z s x) := by
  have hg := slopeGap_pos ht htZ hZ
  have hslope := streamSlope_sub ht.ne' (ht.trans htZ).ne' s
  have hf := scaledSwitch hg.ne' s
  have hb := (switchX_bounds ht htZ hZ hts hsZ).2
  have hL : centralStream t s x - lowerStream Z s x = slopeGap t Z * (x-switchX t Z s) := by
    unfold centralStream lowerStream
    nlinarith [congrArg (fun v : ℝ => v*x) hslope]
  have hU : upperStream Z s x - centralStream t s x = slopeGap t Z * (s-switchX t Z s-x) := by
    unfold centralStream upperStream
    nlinarith [congrArg (fun v : ℝ => v*(s-x)) hslope]
  have hLU : lowerStream Z s x ≤ upperStream Z s x := by
    nlinarith [mul_nonneg hg.le (show 0 ≤ s-2*switchX t Z s by linarith)]
  unfold clippedStream
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    have h := mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hx)
    rw [max_eq_left (by linarith), min_eq_right hLU]
  · intro hl hu
    have hl' := mul_nonneg hg.le (sub_nonneg.mpr hl)
    have hu' := mul_nonneg hg.le (sub_nonneg.mpr hu)
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  · intro hx
    have h := mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hx)
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Nonzero component on either side branch. -/
def side (Z s : ℝ) : ℝ := -(1/Z) + 3 * (s-Z/2)

theorem center_nonpos {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1/3) :
    center s t ≤ 0 := by
  have hm : s*t ≤ (1/3 : ℝ)*(1/3) :=
    mul_le_mul hs (hts.trans hs) ht.le (by norm_num)
  have h : 3*(s/2-t/4) ≤ 1/(2*t) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg t]
  unfold center
  linarith

theorem side_nonpos {s Z : ℝ} (hZ : 0 < Z) (hs : s ≤ Z) (hsmall : Z ≤ 1/3) :
    side Z s ≤ 0 := by
  have hm := mul_self_le_mul_self hZ.le hsmall
  have hsZ := mul_le_mul_of_nonneg_right hs hZ.le
  have h : 3*(s-Z/2) ≤ 1/Z := by
    apply (le_div_iff₀ hZ).2
    nlinarith [sq_nonneg Z]
  unfold side
  linarith

theorem jump_side_to_center {p Z : ℝ} (hp : p ≠ 0) (hZ : Z ≠ 0) (s : ℝ) :
    2 * center s p - side Z s = (Z-p) * (-(1/(p*Z)) + 3/2) := by
  unfold center side
  field_simp
  ring

/-- Loser test inequality when the field stays central all the way to the
reserve. At the reserve the two traces coincide. -/
theorem centralLoser_nonpos {e s : ℝ} (he : 0 < e) (hes : e ≤ s) (hs : s ≤ 1/3)
    {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) (hconv : ConvexOn ℝ univ φ) (hm : Monotone φ) :
    cornerLoserAction s e (center s e) (center s e) φ ≤ 0 := by
  have hk := center_nonpos he hes hs
  apply cornerLoserAction_nonpos he hes hs hk hk (by linarith) hc hconv hm

/-- Both mirror-image side branches satisfy the loser test inequality. -/
theorem sideLoser_nonpos {p s Z : ℝ} (hp : 0 < p) (hps : p ≤ s) (hsZ : s ≤ Z)
    (hZ : Z ≤ 1/3) {φ : ℝ × ℝ → ℝ} (hc : Continuous φ)
    (hconv : ConvexOn ℝ univ φ) (hm : Monotone φ) :
    cornerLoserAction s p (side Z s) 0 φ ≤ 0 ∧ cornerLoserAction s p 0 (side Z s) φ ≤ 0 := by
  have hpZ := hps.trans hsZ
  have hZpos := hp.trans_le hpZ
  have hw := side_nonpos hZpos hsZ hZ
  have hj := switchJump_nonpos hp hpZ hZ
  rw [← jump_side_to_center hp.ne' hZpos.ne' s] at hj
  constructor
  · exact cornerLoserAction_nonpos hp hps (hsZ.trans hZ) hw le_rfl (by linarith) hc hconv hm
  · exact cornerLoserAction_nonpos hp hps (hsZ.trans hZ) le_rfl hw (by linarith) hc hconv hm

/-- With the winner fixed in the right half of its level, increasing the
loser level can switch from the upper branch to the central branch only once. -/
theorem winnerFixed_switch {e s Z x : ℝ} (he : 0 < e) (hes : e ≤ s)
    (hsZ : s < Z) (hZ : Z ≤ 1/3) (hx : s/2 ≤ x) (hxs : x ≤ s) :
    (∀ t ∈ Icc e s, lowerStream Z s x ≤ centralStream t s x) ∧
    ((∀ t ∈ Icc e s, centralStream t s x ≤ upperStream Z s x) ∨
      ∃ p ∈ Icc e s, centralStream p s x = upperStream Z s x ∧
        (∀ t ∈ Icc e p, upperStream Z s x ≤ centralStream t s x) ∧
        (∀ t ∈ Icc p s, centralStream t s x ≤ upperStream Z s x)) := by
  have hs := he.trans_le hes
  have hZpos := hs.trans hsZ
  have hslope : ∀ t ∈ Icc e s, ∀ r ∈ Icc e s, t ≤ r →
      streamSlope r s ≤ streamSlope t s := by
    intro t ht r hr htr
    rcases htr.eq_or_lt with h | h
    · subst r; exact le_rfl
    · have htp := he.trans_le ht.1
      have hgap := slopeGap_pos htp h (hr.2.trans (hsZ.le.trans hZ))
      linarith [streamSlope_sub htp.ne' (htp.trans h).ne' s]
  have hanti : AntitoneOn (fun r => centralStream r s x) (Icc e s) := by
    intro r hr t ht hrt
    unfold centralStream
    nlinarith [mul_nonneg (show 0 ≤ 2*x-s by linarith)
      (sub_nonneg.mpr (hslope r hr t ht hrt))]
  have hbase : centralStream s s x = x/s := by
    unfold centralStream streamSlope
    field_simp
    ring
  have hdelta : 0 ≤ 1/s - streamSlope Z s := by
    have hg := slopeGap_pos hs hsZ hZ
    have hf := streamSlope_sub hs.ne' hZpos.ne' s
    simp only [streamSlope, sub_self, mul_zero, zero_div, add_zero] at hf
    unfold streamSlope
    linarith
  have hL : lowerStream Z s x ≤ centralStream s s x := by
    rw [hbase]
    unfold lowerStream
    rw [div_eq_mul_inv] at *
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) hdelta]
  have hU : centralStream s s x ≤ upperStream Z s x := by
    rw [hbase]
    unfold upperStream
    have hd := mul_nonneg (sub_nonneg.mpr hxs) hdelta
    rw [one_div, div_eq_mul_inv] at *
    nlinarith [mul_inv_cancel₀ hs.ne']
  have htend : s ∈ Icc e s := ⟨hes, le_rfl⟩
  have hstart : e ∈ Icc e s := ⟨le_rfl, hes⟩
  refine ⟨fun t ht => hL.trans (hanti ht htend ht.2), ?_⟩
  by_cases h : centralStream e s x ≤ upperStream Z s x
  · exact Or.inl (fun t ht => (hanti hstart ht ht.1).trans h)
  · right
    have hne : ∀ t ∈ Icc e s, t ≠ 0 := fun t ht => (he.trans_le ht.1).ne'
    have hcont : ContinuousOn (fun t => centralStream t s x) (Icc e s) := by
      unfold centralStream streamSlope
      fun_prop (disch := assumption)
    obtain ⟨p, hp, heq⟩ := intermediate_value_Icc' hes hcont ⟨hU, le_of_not_ge h⟩
    refine ⟨p, hp, heq, ?_, ?_⟩
    · intro t ht
      rw [← heq]
      exact hanti ⟨ht.1, ht.2.trans hp.2⟩ hp ht.2
    · intro t ht
      rw [← heq]
      exact hanti hp ⟨hp.1.trans ht.1, ht.2⟩ ht.1

/-- Reflection exchanges the two side streams and preserves the central rule
up to the same additive complement. It transfers the preceding switch
description to the left half. -/
theorem reflect_stream (t Z s x : ℝ) :
    lowerStream Z s (s-x) = 1-upperStream Z s x ∧
    upperStream Z s (s-x) = 1-lowerStream Z s x ∧
    centralStream t s (s-x) = 1-centralStream t s x := by
  unfold lowerStream upperStream centralStream
  constructor
  · ring
  constructor <;> ring

end

end

end ShiftedAuction.Boundary
