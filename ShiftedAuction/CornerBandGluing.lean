module
public import ShiftedAuction.CornerBand
public import ShiftedAuction.MiddleStrip
import Mathlib.Tactic

/-! # Matching the exterior fluxes

The line integral at a fixed total uses the restriction of the actual
stream to that line. Adjacent formulas can have different derivatives in
the normal direction; equality of the restrictions gives exactly the
tangential derivative that appears in the flux.
-/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal

def fullBand (a b : ℝ) := levelCell a b (fun _ => 0) id

def streamTrace (A v : ℝ × ℝ → ℝ) (s : ℝ) :=
  ∫ u in (0:ℝ)..1,
    (s*(3*s/2-1)+deriv (fun t => A (bandPoint (s,t))) u)*v (bandPoint (s,u))

structure BandBalance (a b : ℝ) (F v : ℝ × ℝ → ℝ) (trace : ℝ → ℝ) : Prop where
  fluxIntegrable : IntegrableOn F (fullBand a b)
  testIntegrable : IntegrableOn v (fullBand a b)
  integral_eq : (∫ q in fullBand a b,F q) = trace b - trace a - 3*∫ q in fullBand a b,v q

theorem BandBalance.join {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    {F v : ℝ × ℝ → ℝ} {T : ℝ → ℝ}
    (left : BandBalance a b F v T) (right : BandBalance b d F v T) : BandBalance a d F v T := by
  have he : fullBand a d = fullBand a b ∪ fullBand b d := by
    ext q
    change (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [← Ioc_union_Ioc_eq_Ioc hab hbd,mem_union]
    tauto
  have hd : Disjoint (fullBand a b) (fullBand b d) := by
    apply disjoint_left.mpr
    intro q h1 h2
    exact (not_lt.mpr h1.1.2) h2.1.1
  have hm : MeasurableSet (fullBand b d) := measurableSet_levelCell measurable_const measurable_id
  refine ⟨he ▸ left.fluxIntegrable.union right.fluxIntegrable,
    he ▸ left.testIntegrable.union right.testIntegrable,?_⟩
  rw [he,setIntegral_union hd hm left.fluxIntegrable right.fluxIntegrable,
    setIntegral_union hd hm left.testIntegrable right.testIntegrable,left.integral_eq,right.integral_eq]
  ring

private theorem coord_x {A : ℝ × ℝ → ℝ} (hA : Differentiable ℝ A) (q : ℝ × ℝ) :
    deriv (fun x => A (x,q.2)) q.1 = partialX A q := by
  exact ((hA q).hasFDerivAt.comp_hasDerivAt q.1
    (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))).deriv

private theorem coord_y {A : ℝ × ℝ → ℝ} (hA : Differentiable ℝ A) (q : ℝ × ℝ) :
    deriv (fun y => A (q.1,y)) q.2 = partialY A q := by
  exact ((hA q).hasFDerivAt.comp_hasDerivAt q.2
    (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))).deriv

theorem outer_field_on_band {w : ℝ → ℝ} {l : ℝ × ℝ} {a b : ℝ} {A : ℝ × ℝ → ℝ}
    (hA : Differentiable ℝ A)
    (he : ∀ q : ℝ × ℝ, q.1+q.2 ∈ Icc a b → OuterField.stream w q l = A q) :
    (fun q => OuterField.field w q l) =ᵐ[volume.restrict (fullBand a b)] streamVector A := by
  have hm : MeasurableSet (fullBand a b) := measurableSet_levelCell measurable_const measurable_id
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (ae_off_total b)] with q hq hne
  have hint : (q.1+q.2) ∈ Ioo a b := ⟨hq.1.1,lt_of_le_of_ne hq.1.2 hne⟩
  have hx : (fun x => OuterField.stream w (x,q.2) l) =ᶠ[𝓝 q.1] (fun x => A (x,q.2)) := by
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually (isOpen_Ioo.mem_nhds hint)] with x hx
    exact he (x,q.2) ⟨hx.1.le,hx.2.le⟩
  have hy : (fun y => OuterField.stream w (q.1,y) l) =ᶠ[𝓝 q.2] (fun y => A (q.1,y)) := by
    filter_upwards [(continuousAt_const.add continuousAt_id).eventually (isOpen_Ioo.mem_nhds hint)] with y hy
    exact he (q.1,y) ⟨hy.1.le,hy.2.le⟩
  simp only [OuterField.field,streamVector,hx.deriv_eq,hy.deriv_eq,coord_x hA q,coord_y hA q]

/-- Along the two coordinate axes the radial and strip streams coincide,
irrespective of the blending weight and of the opponent's coordinates. -/
theorem outer_axis_stream (w : ℝ → ℝ) (l : ℝ × ℝ) (hr : 1/3 ≤ OuterField.rho l)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    OuterField.stream w (0,s) l = (1-s)/2 ∧ OuterField.stream w (s,0) l = -(1-s)/2 := by
  have hp := (OuterField.primitive_pos hs).ne'
  have h0 : OuterField.radial s 0 = (1-s)/2 := by unfold OuterField.radial; field_simp; ring
  have h1 : OuterField.radial s s = 0 := by simp [OuterField.radial]
  simp only [OuterField.stream,if_neg (not_lt.mpr hr),OuterField.sumValue,zero_add,add_zero,
    OuterField.alpha,if_pos hs1,OuterField.strip_left hp,OuterField.strip_right hp,h0,h1]
  split_ifs <;> constructor <;> ring

theorem actual_band_balance {w : ℝ → ℝ} {l : ℝ × ℝ} {a b : ℝ} {A v : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 1/3 ≤ OuterField.rho l)
    (hA : LocallyC11 A) {L : ℝ≥0} (hv : LipschitzWith L v)
    (he : ∀ q : ℝ × ℝ, q.1+q.2 ∈ Icc a b → OuterField.stream w q l = A q) :
    BandBalance a b (fun q => fderiv ℝ v q (OuterField.field w q l)) v
      (streamTrace (fun q => OuterField.stream w q l) v) := by
  let B := A ∘ bandPoint
  let V := v ∘ bandPoint
  have hB : LocallyC11 B := hA.comp (LocallyC11.of_contDiff contDiff_bandPoint)
  have diff := hA.contDiff.differentiable (by decide)
  have diffB := hB.contDiff.differentiable (by decide)
  have normLine (s u : ℝ) : (bandPoint (s,u)).1+(bandPoint (s,u)).2=s := by
    simp [bandPoint,cellPoint]
  have leftAxis (s : ℝ) : bandPoint (s,0)=(0,s) := by simp [bandPoint,cellPoint]
  have rightAxis (s : ℝ) : bandPoint (s,1)=(s,0) := by simp [bandPoint,cellPoint]
  have eqF := outer_field_on_band diff he
  have eqFlux : (fun q => fderiv ℝ v q (OuterField.field w q l)) =ᵐ[volume.restrict (fullBand a b)]
      (fun q => fderiv ℝ v q (streamVector A q)) := by
    filter_upwards [eqF] with q hq
    exact congrArg (fderiv ℝ v q) hq
  have sub : fullBand a b ⊆ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b :=
    levelCell_subset_square fun _ _ => ⟨le_rfl,le_rfl⟩
  have compactSq : IsCompact (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) := isCompact_Icc.prod isCompact_Icc
  have igr : IntegrableOn (fun q => (fderiv ℝ v q) (streamVector A q)) (fullBand a b) :=
    streamVector_integrableOn hA hv
  refine ⟨igr.congr_fun_ae eqFlux.symm,
    (hv.continuous.continuousOn.integrableOn_compact compactSq (μ := volume)).mono_set sub,?_⟩
  have iline (s : ℝ) : IntervalIntegrable (fun u => bandLevelFlux B (s,u)*V (s,u)) volume 0 1 := by
    have hy : Continuous (partialY B) :=
      (show ContDiff ℝ 1 (fun T : ((ℝ × ℝ) →L[ℝ] ℝ) => T (0,1)) by fun_prop).continuous.comp hB.gradient.continuous
    have hV : Continuous V := hv.continuous.comp contDiff_bandPoint.continuous
    apply Continuous.intervalIntegrable
    unfold bandLevelFlux
    fun_prop
  have trace_eq (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ u in (0:ℝ)..1,bandLevelFlux B (s,u)*V (s,u)) =
        streamTrace (fun q => OuterField.stream w q l) v s := by
    have hline : (fun u => OuterField.stream w (bandPoint (s,u)) l) = fun u => B (s,u) := by
      funext u
      exact he _ ((normLine s u).symm ▸ hs)
    unfold streamTrace
    rw [hline]
    apply intervalIntegral.integral_congr
    intro u _
    change (s*(3*s/2-1)+partialY B (s,u))*V (s,u) =
      (s*(3*s/2-1)+deriv (fun t => B (s,t)) u)*V (s,u)
    exact congrArg (fun t => (s*(3*s/2-1)+t)*V (s,u)) (coord_y diffB (s,u)).symm
  have axis_eq (s : ℝ) (hs : s ∈ Ioo a b) :
      bandTransverseFlux B (s,1)=0 ∧ bandTransverseFlux B (s,0)=0 := by
    have e0 : (fun r => B (r,0)) =ᶠ[𝓝 s] fun r => (1-r)/2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r h
      change A (bandPoint (r,0)) = _
      rw [← he _ (by rw [normLine]; exact ⟨h.1.le,h.2.le⟩),leftAxis]
      exact (outer_axis_stream w l hr (ha.trans h.1) (h.2.le.trans hb)).1
    have e1 : (fun r => B (r,1)) =ᶠ[𝓝 s] fun r => -((1-r)/2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r h
      change A (bandPoint (r,1)) = _
      rw [← he _ (by rw [normLine]; exact ⟨h.1.le,h.2.le⟩),rightAxis]
      linarith only [(outer_axis_stream w l hr (ha.trans h.1) (h.2.le.trans hb)).2]
    have hbase := ((hasDerivAt_id s).const_sub 1).div_const 2
    simp only [bandTransverseFlux,← coord_x diffB,e0.deriv_eq,e1.deriv_eq,hbase.deriv,hbase.neg.deriv]
    norm_num
  have zeroAxis : (∫ s in a..b,bandTransverseFlux B (s,1)*V (s,1)-bandTransverseFlux B (s,0)*V (s,0)) = 0 := by
    calc
      _ = ∫ _ in a..b,(0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hab
        intro s hs
        simp [(axis_eq s hs).1,(axis_eq s hs).2]
      _ = 0 := by simp
  have green := true_band_green ha.le hab hA hv
  change (∫ q in fullBand a b,fderiv ℝ v q (streamVector A q)) =
    (∫ u in (0:ℝ)..1,bandLevelFlux B (b,u)*V (b,u)-bandLevelFlux B (a,u)*V (a,u)) +
    (∫ s in a..b,bandTransverseFlux B (s,1)*V (s,1)-bandTransverseFlux B (s,0)*V (s,0)) -
    3*∫ q in fullBand a b,v q at green
  rw [integral_congr_ae eqFlux,green,zeroAxis,add_zero,intervalIntegral.integral_sub (iline b) (iline a),
    trace_eq b ⟨hab,le_rfl⟩,trace_eq a ⟨le_rfl,hab⟩]

end
end
end ShiftedAuction.Boundary
