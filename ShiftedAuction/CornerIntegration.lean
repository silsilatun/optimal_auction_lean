module

public import ShiftedAuction.Boundary
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # Area and boundary integrals in level coordinates

The change of variables first takes a point to its level and its first
coordinate. The remaining interval is then rescaled to unit length. The
resulting formula applies to any integrable density, including densities with
jumps across the algebraic switching curves.
-/

namespace ShiftedAuction.Boundary

@[expose] public section

open MeasureTheory Set

noncomputable section

/-- Coordinates `(s,x)` mapped to the physical point `(x,s-x)`. -/
def levelShear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun u := (u.2, u.1-u.2)
  invFun q := (q.1+q.2, q.1)
  left_inv := by intro u; ext <;> dsimp; ring
  right_inv := by intro u; ext <;> dsimp; ring
  measurable_toFun := by
    change Measurable (fun u : ℝ × ℝ => (u.2, u.1-u.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun q : ℝ × ℝ => (q.1+q.2,q.1))
    fun_prop

theorem measurePreserving_levelShear : MeasurePreserving levelShear volume volume := by
  change MeasurePreserving (fun u : ℝ × ℝ => (u.2, u.1-u.2)) volume volume
  simpa only [Measure.volume_eq_prod] using
    (measurePreserving_prod_sub_swap (volume : Measure ℝ) volume)

/-- A physical cell bounded by two graphs of the first coordinate as functions
of the level. Half-open edges allow adjacent cells to partition the domain. -/
def levelCell (a b : ℝ) (lo hi : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1+q.2 ∈ Ioc a b ∧ q.1 ∈ Ioc (lo (q.1+q.2)) (hi (q.1+q.2))}

@[simp] theorem levelShear_mem {a b s x : ℝ} {lo hi : ℝ → ℝ} :
    levelShear (s,x) ∈ levelCell a b lo hi ↔ s ∈ Ioc a b ∧ x ∈ Ioc (lo s) (hi s) := by
  change (x+(s-x) ∈ Ioc a b ∧ x ∈ Ioc (lo (x+(s-x))) (hi (x+(s-x)))) ↔ _
  rw [show x+(s-x) = s by ring]

theorem measurableSet_levelCell {a b : ℝ} {lo hi : ℝ → ℝ}
    (hl : Measurable lo) (hh : Measurable hi) : MeasurableSet (levelCell a b lo hi) := by
  have hs : Measurable (fun q : ℝ × ℝ => q.1 + q.2) := by fun_prop
  exact (measurableSet_Ioc.preimage hs).inter
    ((measurableSet_lt (hl.comp hs) measurable_fst).inter
      (measurableSet_le measurable_fst (hh.comp hs)))

/-- The Jacobian of `(s,x) ↦ (x,s-x)` has absolute value one. -/
theorem integral_levelCell {a b : ℝ} {lo hi : ℝ → ℝ} (hab : a ≤ b)
    (hl : Measurable lo) (hh : Measurable hi) (hle : ∀ s ∈ Ioc a b, lo s ≤ hi s)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (levelCell a b lo hi)) :
    (∫ q in levelCell a b lo hi, f q) =
      ∫ s in a..b, ∫ x in lo s..hi s, f (x,s-x) := by
  classical
  let K := (levelCell a b lo hi).indicator f
  have hm := measurableSet_levelCell (a := a) (b := b) hl hh
  have hK : Integrable K := (integrable_indicator_iff hm).2 hf
  have hshear : Integrable (fun u : ℝ × ℝ => K (levelShear u)) :=
    measurePreserving_levelShear.integrable_comp_of_integrable hK
  calc
    _ = ∫ u : ℝ × ℝ, K (levelShear u) := by
      rw [measurePreserving_levelShear.integral_comp' K]
      exact (integral_indicator hm).symm
    _ = ∫ s : ℝ, ∫ x : ℝ, K (levelShear (s,x)) := by
      rw [Measure.volume_eq_prod] at hshear ⊢
      exact integral_prod _ hshear
    _ = ∫ s : ℝ, (Ioc a b).indicator (fun z => ∫ x in lo z..hi z, f (x,z-x)) s := by
      apply integral_congr_ae
      filter_upwards with s
      by_cases hs : s ∈ Ioc a b
      · rw [Set.indicator_of_mem hs, intervalIntegral.integral_of_le (hle s hs),
          ← integral_indicator measurableSet_Ioc]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ Ioc (lo s) (hi s)
        · have hmem := levelShear_mem.mpr (And.intro hs hx)
          change (levelCell a b lo hi).indicator f (levelShear (s,x)) = _
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
          rfl
        · have hmem : levelShear (s,x) ∉ levelCell a b lo hi :=
            fun h => hx (levelShear_mem.mp h).2
          simp only [K, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem hs]
        have hzero : (fun x : ℝ => K (levelShear (s,x))) = fun _ => 0 := by
          funext x
          apply Set.indicator_of_notMem
          exact fun h => hs (levelShear_mem.mp h).1
        rw [hzero]
        simp
    _ = _ := by rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]

/-- Map from a normalized level segment to the physical cell. -/
def cellPoint (lo hi : ℝ → ℝ) (s u : ℝ) : ℝ × ℝ :=
  let x := lo s + (hi s-lo s)*u
  (x,s-x)

/-- A cell with curvilinear sides has exactly the transverse width as its
area factor. This remains true when the width vanishes at an endpoint. -/
theorem integral_levelCell_unit {a b : ℝ} {lo hi : ℝ → ℝ} (hab : a ≤ b)
    (hl : Measurable lo) (hh : Measurable hi) (hle : ∀ s ∈ Ioc a b, lo s ≤ hi s)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (levelCell a b lo hi)) :
    (∫ q in levelCell a b lo hi, f q) =
      ∫ s in a..b, (hi s-lo s) * (∫ u in (0:ℝ)..1, f (cellPoint lo hi s u)) := by
  rw [integral_levelCell hab hl hh hle hf]
  apply intervalIntegral.integral_congr
  intro s _
  have h := intervalIntegral.smul_integral_comp_add_mul (fun x => f (x,s-x))
    (a := (0 : ℝ)) (b := 1) (hi s-lo s) (lo s)
  simpa [cellPoint, smul_eq_mul] using h.symm

/-- Integral in the physical transverse coordinate, with the induced
normal-flux measure on the level (arclength divided by `√2`). -/
theorem integral_level_line (φ : ℝ × ℝ → ℝ) (p : ℝ) :
    (∫ x in (0:ℝ)..p, φ (x,p-x)) = p * levelAverage φ p := by
  have h := intervalIntegral.smul_integral_comp_mul_right (fun x => φ (x,p-x))
    (a := (0:ℝ)) (b := 1) p
  simpa [levelAverage, smul_eq_mul, sub_mul] using h.symm

private theorem triangle_integrable {p s : ℝ}
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc p s))
    {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) :
    IntegrableOn (fun q : ℝ × ℝ => g (q.1+q.2) * φ q) (levelCell p s (fun _ => 0) id) := by
  let K := Icc ((0,0) : ℝ × ℝ) (s,s) ∩ {q : ℝ × ℝ | q.1+q.2 ∈ Icc p s}
  have hsum : Continuous (fun q : ℝ × ℝ => q.1+q.2) := continuous_fst.add continuous_snd
  have hcomp : IsCompact K := isCompact_Icc.inter_right (isClosed_Icc.preimage hsum)
  have hfun : ContinuousOn (fun q : ℝ × ℝ => g (q.1+q.2) * φ q) K :=
    (hg.comp hsum.continuousOn (fun _ h => h.2)).mul hc.continuousOn
  apply (hfun.integrableOn_compact hcomp).mono_set
  intro q hq
  change q.1+q.2 ∈ Ioc p s ∧ q.1 ∈ Ioc 0 (q.1+q.2) at hq
  have h₁ := hq.1.1
  have h₂ := hq.1.2
  have h₃ := hq.2.1
  have h₄ := hq.2.2
  exact ⟨⟨⟨h₃.le, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨h₁.le, h₂⟩⟩

/-- Coarea on the triangle, in its explicit level coordinates. -/
theorem integral_triangle_levels {p s : ℝ} (hp : 0 ≤ p) (hps : p ≤ s)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc p s))
    {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) :
    (∫ q in levelCell p s (fun _ => 0) id, g (q.1+q.2) * φ q) =
      ∫ z in p..s, z * g z * levelAverage φ z := by
  rw [integral_levelCell hps measurable_const measurable_id
    (fun z hz => hp.trans hz.1.le) (triangle_integrable hg hc)]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only [id_eq]
  have h : (fun x : ℝ => g (x+(z-x)) * φ (x,z-x)) = fun x => g z * φ (x,z-x) := by
    funext x; rw [show x+(z-x) = z by ring]
  rw [h, intervalIntegral.integral_const_mul, integral_level_line]
  ring

/-- On the central interval, the divergence in the two loser coordinates
is twice the derivative of the common component. -/
theorem hasDerivAt_center_level {z : ℝ} (hz : z ≠ 0) (s : ℝ) :
    HasDerivAt (center s) (1/(2*z^2) - 3/4) z := by
  have hden := (hasDerivAt_const z (2:ℝ)).mul (hasDerivAt_id z)
  have hinv := (hasDerivAt_const z (1:ℝ)).div hden (mul_ne_zero (by norm_num) hz)
  have htail := (hasDerivAt_const z (3:ℝ)).mul
    ((hasDerivAt_const z (s/2)).sub ((hasDerivAt_id z).div_const 4))
  convert hinv.neg.add htail using 1
  · rfl
  · change 1/(2*z^2)-3/4 = -((0*(2*z)-1*(0*z+2*1))/(2*z)^2)
        + (0*(s/2-z/4)+3*(0-1/4))
    field_simp
    ring

/-- The signed slice functional in physical coordinates. Both area terms use
two-dimensional Lebesgue measure. The other terms are the origin atom, the
axis traces, and the jump in the integrated normal flux along `x+y=p`. -/
def physicalLoserAction (s p a b : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  φ (0,0) +
    (∫ z in (0 : ℝ)..p, a * φ (0,z) + b * φ (z,0)) +
    (∫ q in levelCell 0 p (fun _ => 0) id, (-3 : ℝ) * φ q) +
    (2 * center s p - a - b) * (∫ x in (0:ℝ)..p, φ (x,p-x)) +
    (∫ z in p..s, center s z * (φ (z,0) + φ (0,z))) +
    ∫ q in levelCell p s (fun _ => 0) id,
      (2 * deriv (center s) (q.1+q.2) - 3) * φ q

theorem physicalLoserAction_eq {s p : ℝ} (hp : 0 < p) (hps : p ≤ s)
    (a b : ℝ) {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) :
    physicalLoserAction s p a b φ = cornerLoserAction s p a b φ := by
  have hzc : ∀ z ∈ Icc p s, z ≠ 0 := fun z h => (hp.trans_le h.1).ne'
  have heq : EqOn (fun z => 2 * deriv (center s) z - 3)
      (fun z => 2 * (1 / (2*z^2) - 3/4) - 3) (Icc p s) := by
    intro z hz
    dsimp only
    rw [(hasDerivAt_center_level (hzc z hz) s).deriv]
  have hdiv : ContinuousOn (fun z => 2 * deriv (center s) z - 3) (Icc p s) := by
    have hn : ∀ z ∈ Icc p s, 2*z^2 ≠ 0 := fun z hz => mul_ne_zero (by norm_num) (pow_ne_zero _ (hzc z hz))
    apply ContinuousOn.congr _ heq
    fun_prop (disch := assumption)
  have hcenter : ContinuousOn (center s) (uIcc p s) := by
    rw [uIcc_of_le hps]
    unfold center
    have h2 : ∀ z ∈ Icc p s, 2*z ≠ 0 := fun z hz => mul_ne_zero (by norm_num) (hzc z hz)
    fun_prop (disch := assumption)
  have hdensity : ContinuousOn density (uIcc p s) := by
    rw [uIcc_of_le hps]
    unfold density
    fun_prop (disch := assumption)
  have hmean := continuous_levelAverage hc
  have haxis : Continuous (fun z : ℝ => a * φ (0,z) + b * φ (z,0)) := by fun_prop
  have hsum : Continuous (fun z : ℝ => φ (z,0) + φ (0,z)) := by fun_prop
  have harea0 := integral_triangle_levels (p := 0) (s := p) le_rfl hp.le
    (g := fun _ => (-3:ℝ)) continuousOn_const hc
  have harea1 := integral_triangle_levels hp.le hps hdiv hc
  have harea1' : (∫ z in p..s, z * (2 * deriv (center s) z - 3) * levelAverage φ z) =
      ∫ z in p..s, density z * levelAverage φ z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hps] at hz
    dsimp only
    rw [(hasDerivAt_center_level (hzc z hz) s).deriv]
    unfold density
    field_simp [hzc z hz]
    ring
  unfold physicalLoserAction cornerLoserAction
  rw [harea0, harea1, harea1', integral_level_line,
    intervalIntegral.integral_sub (f := fun z : ℝ => a * φ (0,z) + b * φ (z,0))
      (g := fun z : ℝ => 3*z * levelAverage φ z) (haxis.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (f := fun z : ℝ => center s z * (φ (z,0) + φ (0,z)))
      (g := fun z : ℝ => density z * levelAverage φ z)
      (hcenter.mul hsum.continuousOn).intervalIntegrable (hdensity.mul hmean.continuousOn).intervalIntegrable]
  have hn : (∫ z in (0:ℝ)..p, z * (-3) * levelAverage φ z) =
      -(∫ z in (0:ℝ)..p, 3*z * levelAverage φ z) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    ring
  rw [hn]
  ring

theorem physicalLoserAction_nonpos {s p a b : ℝ} (hp : 0 < p)
    (hps : p ≤ s) (hs : s ≤ 1/3) (ha : a ≤ 0) (hb : b ≤ 0)
    (hjump : 2 * center s p - a - b ≤ 0) {φ : ℝ × ℝ → ℝ}
    (hc : Continuous φ) (hconv : ConvexOn ℝ univ φ) (hm : Monotone φ) :
    physicalLoserAction s p a b φ ≤ 0 := by
  rw [physicalLoserAction_eq hp hps a b hc]
  exact cornerLoserAction_nonpos hp hps hs ha hb hjump hc hconv hm

/-- The actual field read by a loser of total value `z` when the winner is
`(x,s-x)`. Ties between an axis branch and the central branch use the latter. -/
def cornerField (Z e s x z : ℝ) : ℝ × ℝ :=
  let t := max e z
  if upperStream Z s x < centralStream t s x then (side Z s, 0)
  else if centralStream t s x < lowerStream Z s x then (0, side Z s)
  else (center s t, center s t)

private theorem rightFieldPieces {Z e s x : ℝ} (he : 0 < e) (hes : e ≤ s)
    (hsZ : s < Z) (hZ : Z ≤ 1/3) (hx : s/2 ≤ x) (hxs : x ≤ s) :
    ∃ p ∈ Icc e s, ∃ a b : ℝ, a ≤ 0 ∧ b ≤ 0 ∧ 2 * center s p - a - b ≤ 0 ∧
      (∀ z ∈ Ioo 0 p, cornerField Z e s x z = (a,b)) ∧
      ∀ z ∈ Ioo p s, cornerField Z e s x z = (center s z,center s z) := by
  obtain ⟨hlower, h⟩ := winnerFixed_switch he hes hsZ hZ hx hxs
  have hbase : e ∈ Icc e s := ⟨le_rfl, hes⟩
  have hsmall := hsZ.le.trans hZ
  by_cases heU : centralStream e s x ≤ upperStream Z s x
  · have hc : ∀ t ∈ Icc e s, centralStream t s x ≤ upperStream Z s x := by
      intro t ht
      rcases ht.1.eq_or_lt with h | h
      · rwa [← h]
      · have hg := slopeGap_pos he h (ht.2.trans hsmall)
        have hslope := streamSlope_sub he.ne' (he.trans h).ne' s
        unfold centralStream at heU ⊢
        nlinarith [mul_nonneg (show 0 ≤ 2*x-s by linarith)
          (show 0 ≤ streamSlope e s - streamSlope t s by linarith)]
    have hk := center_nonpos he hes hsmall
    refine ⟨e, hbase, center s e, center s e, hk, hk, by linarith, ?_, ?_⟩
    · intro z hz
      simp only [cornerField, max_eq_left hz.2.le, ite_eq_right (not_lt.mpr heU),
        ite_eq_right (not_lt.mpr (hlower e hbase))]
    · intro z hz
      have hzI : z ∈ Icc e s := ⟨hz.1.le,hz.2.le⟩
      simp only [cornerField, max_eq_right hz.1.le, ite_eq_right (not_lt.mpr (hc z hzI)),
        ite_eq_right (not_lt.mpr (hlower z hzI))]
  · obtain ⟨p, hp, heq, _, hafter⟩ := h.resolve_left (fun h => heU (h e hbase))
    have hep : e < p := lt_of_le_of_ne hp.1 (fun heq' => heU (heq' ▸ heq.le))
    have hx' : s/2 < x := by
      apply lt_of_le_of_ne hx
      intro hx0
      have heqcp : centralStream e s x = centralStream p s x := by
        unfold centralStream
        rw [show 2*x-s = 0 by linarith]
        ring
      exact heU (heqcp.trans heq).le
    have hbefore : ∀ r ∈ Ico e p, upperStream Z s x < centralStream r s x := by
      intro r hr
      have hrpos := he.trans_le hr.1
      have hgap := slopeGap_pos hrpos hr.2 (hp.2.trans hsmall)
      have hsl := streamSlope_sub hrpos.ne' (he.trans_le hp.1).ne' s
      rw [← heq]
      unfold centralStream
      nlinarith [mul_pos (show 0 < 2*x-s by linarith)
        (show 0 < streamSlope r s - streamSlope p s by linarith)]
    have hZpos := (he.trans_le hes).trans hsZ
    have hside := side_nonpos hZpos hsZ.le hZ
    have hjump := switchJump_nonpos (he.trans_le hp.1) (hp.2.trans hsZ.le) hZ
    rw [← jump_side_to_center (he.trans_le hp.1).ne' hZpos.ne' s] at hjump
    refine ⟨p, hp, side Z s, 0, hside, le_rfl, by linarith, ?_, ?_⟩
    · intro z hz
      have hr : max e z ∈ Ico e p := ⟨le_max_left _ _, max_lt hep hz.2⟩
      simp [cornerField, hbefore _ hr]
    · intro z hz
      have hpz : z ∈ Icc p s := ⟨hz.1.le,hz.2.le⟩
      have hez : e ≤ z := hp.1.trans hz.1.le
      simp only [cornerField, max_eq_right hez, ite_eq_right (not_lt.mpr (hafter z hpz)),
        ite_eq_right (not_lt.mpr (hlower z ⟨hez,hz.2.le⟩))]

private theorem reflect_cornerField {Z e s : ℝ} (he : 0 < e) (hes : e ≤ s)
    (hsZ : s < Z) (hZ : Z ≤ 1/3) (x z : ℝ) :
    cornerField Z e s (s-x) z = (cornerField Z e s x z).swap := by
  obtain ⟨hL,hU,hC⟩ := reflect_stream (max e z) Z s x
  have hLU : lowerStream Z s x ≤ upperStream Z s x := by
    have hgap := slopeGap_pos (he.trans_le hes) hsZ hZ
    have hsl := streamSlope_sub (he.trans_le hes).ne' ((he.trans_le hes).trans hsZ).ne' s
    have hsne := (he.trans_le hes).ne'
    have hslope : streamSlope Z s ≤ 1/s := by
      have h : streamSlope s s = 1/s := by simp [streamSlope]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hslope (he.le.trans hes)
    unfold lowerStream upperStream
    rw [one_div, mul_inv_cancel₀ hsne] at hmul
    linarith [show (s-x)*streamSlope Z s = s*streamSlope Z s-x*streamSlope Z s by ring]
  unfold cornerField
  dsimp only
  rw [hL,hU,hC]
  by_cases h1 : upperStream Z s x < centralStream (max e z) s x
  · simp [h1, show ¬ 1-lowerStream Z s x < 1-centralStream (max e z) s x by linarith,
      show 1-centralStream (max e z) s x < 1-upperStream Z s x by linarith]
  · by_cases h2 : centralStream (max e z) s x < lowerStream Z s x
    · simp [h1, h2, show 1-lowerStream Z s x < 1-centralStream (max e z) s x by linarith]
    · simp [h1, h2, show ¬ 1-lowerStream Z s x < 1-centralStream (max e z) s x by linarith,
        show ¬ 1-centralStream (max e z) s x < 1-upperStream Z s x by linarith]

/-- For each winner in the open corner there is an actual switching level
whose traces reproduce the physical field and whose loser measure gives a
nonpositive integral against **every** admissible test. -/
theorem cornerLoserCertificate {Z e s x : ℝ} (he : 0 < e) (hes : e ≤ s)
    (hsZ : s < Z) (hZ : Z ≤ 1/3) (hx : 0 ≤ x) (hxs : x ≤ s) :
    ∃ p ∈ Icc e s, ∃ a b : ℝ,
      (∀ z ∈ Ioo 0 p, cornerField Z e s x z = (a,b)) ∧
      (∀ z ∈ Ioo p s, cornerField Z e s x z = (center s z,center s z)) ∧
      ∀ φ : ℝ × ℝ → ℝ, Continuous φ → ConvexOn ℝ univ φ → Monotone φ →
        physicalLoserAction s p a b φ ≤ 0 := by
  by_cases h : s/2 ≤ x
  · obtain ⟨p, hp, a, b, ha, hb, hj, hl, hu⟩ := rightFieldPieces he hes hsZ hZ h hxs
    exact ⟨p,hp,a,b,hl,hu,fun _ hc hv hm =>
      physicalLoserAction_nonpos (he.trans_le hp.1) hp.2 (hsZ.le.trans hZ) ha hb hj hc hv hm⟩
  · obtain ⟨p,hp,a,b,ha,hb,hj,hl,hu⟩ :=
      rightFieldPieces (x := s-x) he hes hsZ hZ (by linarith) (by linarith)
    have hflip (z : ℝ) : cornerField Z e s x z = (cornerField Z e s (s-x) z).swap := by
      simpa only [sub_sub_cancel] using reflect_cornerField he hes hsZ hZ (s-x) z
    refine ⟨p,hp,b,a,?_,?_,fun _ hc hv hm =>
      physicalLoserAction_nonpos (he.trans_le hp.1) hp.2 (hsZ.le.trans hZ) hb ha (by linarith) hc hv hm⟩
    · intro z hz; rw [hflip z, hl z hz]; rfl
    · intro z hz; rw [hflip z, hu z hz]; rfl

end

end

end ShiftedAuction.Boundary
