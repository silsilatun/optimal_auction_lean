module
public import ShiftedAuction.CornerStreamGreen
public import ShiftedAuction.CornerStreamRegular
public import ShiftedAuction.CornerPolygon
public import ShiftedAuction.CornerPartition
import Mathlib.Tactic

/-! # A stream on a physical level band below one

This statement is independent of the opponent. A stream on a closed band
may be represented by any regular extension agreeing in a neighborhood of
its interior. The boundary terms use only the tangential derivative of
the stream on the bounding lines.
-/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal

def bandPoint (q : ℝ × ℝ) := cellPoint (fun _ => 0) id q.1 q.2
def streamVector (A : ℝ × ℝ → ℝ) (h : ℝ × ℝ) :=
  (3*h.1/2-1/2-partialY A h,3*h.2/2-1/2+partialX A h)

theorem contDiff_bandPoint : ContDiff ℝ 2 bandPoint := by
  unfold bandPoint cellPoint
  fun_prop

private theorem deriv_pair (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (x y : ℝ) :
    (fderiv ℝ v q) (x,y) = x*partialX v q+y*partialY v q := by
  rw [show (x,y) = x • ((1,0):ℝ × ℝ) + y • ((0,1):ℝ × ℝ) by ext <;> simp,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

private theorem band_chart_partials {A : ℝ × ℝ → ℝ} (hA : Differentiable ℝ A) (s u : ℝ) :
    partialX (A ∘ bandPoint) (s,u) =
      u*partialX A (bandPoint (s,u))+(1-u)*partialY A (bandPoint (s,u)) ∧
    partialY (A ∘ bandPoint) (s,u) =
      s*partialX A (bandPoint (s,u))-s*partialY A (bandPoint (s,u)) := by
  have hc := (hA (bandPoint (s,u))).hasFDerivAt.comp (s,u)
    (contDiff_bandPoint.differentiable (by decide) _).hasFDerivAt
  have hb₁ : HasDerivAt (fun r => bandPoint (r,u)) (u,1-u) s := by
    have hx := (hasDerivAt_id s).mul_const u
    convert HasDerivAt.prodMk hx ((hasDerivAt_id s).sub hx) using 1
    · funext r; simp [bandPoint,cellPoint]
    · simp
  have hb₂ : HasDerivAt (fun t => bandPoint (s,t)) (s,-s) u := by
    have hx := (hasDerivAt_id u).const_mul s
    convert HasDerivAt.prodMk hx ((hasDerivAt_const u s).sub hx) using 1
    · funext t; simp [bandPoint,cellPoint]
    · simp
  have ex := hc.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s u))
  have ey := hc.comp_hasDerivAt u (HasDerivAt.prodMk (hasDerivAt_const u s) (hasDerivAt_id u))
  have tx := (hA (bandPoint (s,u))).hasFDerivAt.comp_hasDerivAt s hb₁
  have ty := (hA (bandPoint (s,u))).hasFDerivAt.comp_hasDerivAt u hb₂
  have hfp := hc.fderiv
  constructor
  · change fderiv ℝ (A ∘ bandPoint) (s,u) (1,0) = _
    rw [hfp]
    exact (ex.unique tx).trans (deriv_pair A _ _ _)
  · change fderiv ℝ (A ∘ bandPoint) (s,u) (0,1) = _
    rw [hfp]
    calc
      _ = fderiv ℝ A (bandPoint (s,u)) (s,-s) := ey.unique ty
      _ = _ := by rw [deriv_pair]; ring

theorem band_normal_components {A : ℝ × ℝ → ℝ} (hA : Differentiable ℝ A) (s u : ℝ) :
    let k := streamVector A (bandPoint (s,u))
    s*(k.1+k.2) = bandLevelFlux (A ∘ bandPoint) (s,u) ∧
    k.1-u*(k.1+k.2) = bandTransverseFlux (A ∘ bandPoint) (s,u) := by
  obtain ⟨hx,hy⟩ := band_chart_partials hA s u
  dsimp only
  rw [bandLevelFlux,bandTransverseFlux,hx,hy]
  dsimp only [streamVector]
  have h₁ : (bandPoint (s,u)).1 = s*u := by simp [bandPoint,cellPoint]
  have h₂ : (bandPoint (s,u)).2 = s-s*u := by simp [bandPoint,cellPoint]
  rw [h₁,h₂]
  constructor <;> ring

theorem continuous_partial {A : ℝ × ℝ → ℝ} (hA : LocallyC11 A)
    (η : ℝ × ℝ) : Continuous (fun q => fderiv ℝ A q η) :=
  (show ContDiff ℝ 1 (fun T : ((ℝ × ℝ) →L[ℝ] ℝ) => T η) by fun_prop).continuous.comp
    hA.gradient.continuous

theorem streamVector_integrableOn {a b : ℝ} {A v : ℝ × ℝ → ℝ}
    (hA : LocallyC11 A) {L : ℝ≥0} (hv : LipschitzWith L v) :
    IntegrableOn (fun q => (fderiv ℝ v q) (streamVector A q)) (levelCell a b (fun _ => 0) id) := by
  have hx : Continuous (fun q => (streamVector A q).1) := by
    have hh : Continuous (partialY A) := continuous_partial hA (0,1)
    unfold streamVector
    fun_prop
  have hy : Continuous (fun q => (streamVector A q).2) := by
    have hh : Continuous (partialX A) := continuous_partial hA (1,0)
    unfold streamVector
    fun_prop
  have sub : levelCell a b (fun _ => 0) id ⊆ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b :=
    levelCell_subset_square fun _ _ => ⟨le_rfl,le_rfl⟩
  have compactSq : IsCompact (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) := isCompact_Icc.prod isCompact_Icc
  have first := (weighted_gradient_integrable hv hx (1,0) compactSq).mono_set sub
  have second := (weighted_gradient_integrable hv hy (0,1) compactSq).mono_set sub
  apply (first.add second).congr_fun_ae
  filter_upwards with q
  exact (deriv_pair v q (streamVector A q).1 (streamVector A q).2).symm

theorem true_band_green {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {A v : ℝ × ℝ → ℝ}
    (hA : LocallyC11 A) {L : ℝ≥0} (hv : LipschitzWith L v) :
    let K := streamVector A
    let W := levelCell a b (fun _ => 0) id
    let B := A ∘ bandPoint
    let V := v ∘ bandPoint
    (∫ q in W,(fderiv ℝ v q) (K q)) =
      (∫ u in (0:ℝ)..1,bandLevelFlux B (b,u)*V (b,u)-bandLevelFlux B (a,u)*V (a,u)) +
      (∫ s in a..b,bandTransverseFlux B (s,1)*V (s,1)-bandTransverseFlux B (s,0)*V (s,0)) -
      3*∫ q in W,v q := by
  let K := streamVector A
  let W := levelCell a b (fun _ => 0) id
  let R := Ioc a b ×ˢ Ioc (0:ℝ) 1
  let B := A ∘ bandPoint
  let V := v ∘ bandPoint
  have hB : LocallyC11 B := hA.comp (LocallyC11.of_contDiff contDiff_bandPoint)
  have chartC1 : ContDiff ℝ 1 bandPoint := contDiff_bandPoint.of_le (by decide)
  have hV : LocallyLipschitz V :=
    hv.locallyLipschitz.comp chartC1.locallyLipschitz
  have hP : Continuous (bandLevelFlux B) := by
    have hp : Continuous (partialY B) := continuous_partial hB (0,1)
    unfold bandLevelFlux
    fun_prop
  have hQ : Continuous (bandTransverseFlux B) := by
    have hp : Continuous (partialX B) := continuous_partial hB (1,0)
    unfold bandTransverseFlux
    fun_prop
  have subrect : R ⊆ Icc a b ×ˢ Icc (0:ℝ) 1 := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have toSq : W ⊆ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b :=
    levelCell_subset_square fun _ _ => ⟨le_rfl,le_rfl⟩
  have hcomp : IsCompact (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) := isCompact_Icc.prod isCompact_Icc
  have ith : IntegrableOn (fun q => (fderiv ℝ v q) (K q)) W := streamVector_integrableOn hA hv
  have iv := (hv.continuous.continuousOn.integrableOn_compact hcomp (μ := volume)).mono_set toSq
  have il := (weightedPartial_first_integrable hV hP a b 0 1).mono_set subrect
  have it := (weightedPartial_integrable hV hQ a b 0 1).mono_set subrect
  have ij : IntegrableOn (fun q => bandLevelFlux B q*coordDerivX V q+
      bandTransverseFlux B q*coordDerivY V q) (Ioc a b ×ˢ Ioc (0:ℝ) 1) := il.add it
  have hsg := stream_band_green hab (hB.contDiff.differentiable (by decide)) hB.gradient hV
  have hle : ∀ s ∈ Ioc a b, (0:ℝ) ≤ id s := fun s hs => ha.trans hs.1.le
  have hg : (∫ q in W,(fderiv ℝ v q) (K q)) =
      ∫ q in R,bandLevelFlux B q*coordDerivX V q+bandTransverseFlux B q*coordDerivY V q := by
    rw [rectangleIntegral hab zero_le_one ij]
    rw [integral_levelCell_unit hab measurable_const measurable_id hle ith]
    apply intervalIntegral.integral_congr_ae
    have hd : ∀ᵐ q : ℝ × ℝ ∂volume, DifferentiableAt ℝ v q := by
      rw [Measure.volume_eq_prod]; exact hv.ae_differentiableAt
    filter_upwards [ae_cellPoint hd (fun _ => 0) id] with s hs
    intro hsa
    rw [uIoc_of_le hab] at hsa
    have hpos := ha.trans_lt hsa.1
    have hne : id s - (0:ℝ) ≠ 0 := by simpa using hpos.ne'
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hs hne] with u hu
    intro _
    simp only [id_eq,sub_zero]
    have H := cell_flux_at (lo := fun _ : ℝ => (0:ℝ)) (hi := id) (v := v) (s := s) (u := u)
      (differentiableAt_const (0:ℝ)) differentiableAt_id hu (K (bandPoint (s,u))).1 (K (bandPoint (s,u))).2
    simp only [id_eq,sub_zero,cellSpeed,deriv_const,deriv_id,one_mul,zero_add] at H
    obtain ⟨hl,ht⟩ := band_normal_components (hA.contDiff.differentiable (by decide)) s u
    change s*(fderiv ℝ v (bandPoint (s,u))) (K (bandPoint (s,u))) = _
    let k := K (bandPoint (s,u))
    have hdv : fderiv ℝ v (bandPoint (s,u)) k=k.1*partialX v (bandPoint (s,u))+k.2*partialY v (bandPoint (s,u)) :=
      deriv_pair v _ _ _
    change s*(k.1*partialX v (bandPoint (s,u))+k.2*partialY v (bandPoint (s,u))) =
      (k.1-u*(k.1+k.2))*coordDerivY V (s,u)+(s*(k.1+k.2))*coordDerivX V (s,u) at H
    rw [hdv]
    rw [H,ht,hl]
    exact add_comm _ _
  have mass : (∫ q in R,3*q.1*V q) = 3*∫ q in W,v q := by
    have him : IntegrableOn (fun q : ℝ × ℝ => 3*q.1*V q) R :=
      (((continuous_const.mul continuous_fst).mul hV.continuous).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) (μ := volume)).mono_set subrect
    rw [rectangleIntegral hab zero_le_one him,integral_levelCell_unit hab measurable_const measurable_id hle iv,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change (∫ u in (0:ℝ)..1,(3*s)*V (s,u)) = 3*((s-0)*(∫ u in (0:ℝ)..1,V (s,u)))
    rw [intervalIntegral.integral_const_mul]
    ring
  change (∫ q in W,(fderiv ℝ v q) (K q)) = _
  rw [hg,hsg,mass]

end
end
end ShiftedAuction.Boundary
