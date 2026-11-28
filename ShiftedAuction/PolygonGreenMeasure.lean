import ShiftedAuction.PolygonInterior
import ShiftedAuction.PolygonExit
import ShiftedAuction.OuterLoser
import Mathlib.Tactic

/-! The weak Green formula on the physical losing polygon. All axis
integrals cancel. Each remaining endpoint carries the coefficient of the
true field, less the square-edge charge when that endpoint is on the square. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Boundary

private theorem boundary_exit {h : ℝ × ℝ} {S : ℝ × ℝ → ℝ × ℝ} {P d φ : ℝ × ℝ → ℝ}
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2) (hP : Continuous P) (hφ : Continuous φ)
    (he : EqOn (fun q => (S q).1) P (closedPolygon h))
    (hb : IntervalIntegrable ((fieldRows h S d).boundary φ) volume 0 (fieldRows h S d).top) :
    let R := fieldRows h S d
    (∫ t in (0:ℝ)..R.top, R.boundary φ t) +
      (∫ t in (0:ℝ)..R.top, P (R.stop t,t)*φ (R.stop t,t)-P (0,t)*φ (0,t)) = exitRow h S φ := by
  let R := fieldRows h S d
  have htop : 0 ≤ R.top := le_min (le_min zero_le_one (by linarith)) (add_nonneg h₁ h₂)
  have hstop : Continuous R.stop := by change Continuous (rowEnd h.1 (h.1+h.2)); unfold rowEnd; fun_prop
  have hi : IntervalIntegrable (fun t => P (R.stop t,t)*φ (R.stop t,t)-P (0,t)*φ (0,t)) volume 0 R.top :=
    (((hP.mul hφ).comp (hstop.prodMk continuous_id)).sub
      ((hP.mul hφ).comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id))).intervalIntegrable 0 R.top
  change (∫ t in (0:ℝ)..R.top, R.boundary φ t) +
    (∫ t in (0:ℝ)..R.top, P (R.stop t,t)*φ (R.stop t,t)-P (0,t)*φ (0,t)) = exitRow h S φ
  change IntervalIntegrable (R.boundary φ) volume 0 R.top at hb
  rw [← intervalIntegral.integral_add hb hi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le htop] at ht
  have hr : 0 ≤ R.stop t := le_min (le_min zero_le_one (by linarith))
    (sub_nonneg.mpr (ht.2.trans (min_le_right ..)))
  have e0 := he (row_mem_closedPolygon (h:=h) ht ⟨le_rfl,hr⟩)
  have eR := he (row_mem_closedPolygon (h:=h) ht ⟨hr,le_rfl⟩)
  change (S (0,t)).1*φ (0,t)-R.edge t*φ (R.stop t,t) +
    (P (R.stop t,t)*φ (R.stop t,t)-P (0,t)*φ (0,t)) = ((S (R.stop t,t)).1-R.edge t)*φ (R.stop t,t)
  rw [← e0,← eR]
  ring

theorem physical_loser_green_pair (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h) ∧
      LowSigns (sumValue h) (activeWeight w (sumValue h)) dw)
    {φ : ℝ × ℝ → ℝ} (hφ : LipschitzWith 2 φ) :
    IntegrableOn (fun q => (fderiv ℝ φ q) (field w h q)) (losingPolygon h) ∧
    physicalLoser w h φ + (∫ q in losingPolygon h, (fderiv ℝ φ q) (field w h q)) +
      3*(∫ q in losingPolygon h, φ q) = polygonExit h (field w h) φ := by
  let a := min 1 (h.1+1/3)
  let b := min 1 (h.2+1/3)
  let s := sumValue h
  let S := field w h
  let K := losingPolygon h
  let R := physicalRows w h
  let C := fieldRows h.swap (transposedField S) (transposedDensity (physicalColDensity w h))
  have hswap : sumValue h.swap = s := by dsimp [s,sumValue]; ring
  obtain ⟨P,hP,eP⟩ := regular_field_extension w h₁.1 h₂.1 hs hS hK (fun hlo => by
    obtain ⟨dw,hd,_⟩ := hw hlo; exact ⟨dw,hd⟩)
  obtain ⟨T,hT,eT⟩ := regular_field_extension (h:=h.swap) w h₂.1 h₁.1 (by rwa [hswap]) (by rwa [hswap])
    (by rwa [hswap]) (fun hlo => by rw [hswap] at hlo ⊢; obtain ⟨dw,hd,_⟩ := hw hlo; exact ⟨dw,hd⟩)
  let Q (q : ℝ × ℝ) := T q.swap
  have hQ : LocallyLipschitz Q := hT.comp (show ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) from
    contDiff_snd.prodMk contDiff_fst).locallyLipschitz
  have eT' : EqOn (fun q => (transposedField S q).1) T (closedPolygon h.swap) := by
    change EqOn (fun q => (transposedField (field w h) q).1) _ _
    rwa [physical_field_transpose]
  have eQ : EqOn (fun q => (S q).2) Q (closedPolygon h) :=
    fun q hq => eT' ((closedPolygon_swap h q.swap).1 hq)
  have hrect : K ⊆ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b := polygon_rect_subset a b s
  have hcmp : IsCompact (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := isCompact_Icc.prod isCompact_Icc
  have hiφ : IntegrableOn φ K := (hφ.continuous.continuousOn.integrableOn_compact hcmp).mono_set hrect
  let X (q : ℝ × ℝ) := dX P q*φ q
  let Y (q : ℝ × ℝ) := dY Q q*φ q
  let A (q : ℝ × ℝ) := P q*(fderiv ℝ φ q) (1,0)
  let B (q : ℝ × ℝ) := Q q*(fderiv ℝ φ q) (0,1)
  have iX : IntegrableOn X K := ((weightedPartial_first_integrable hP hφ.continuous 0 a 0 b).mono_set
    hrect).congr_fun_ae (.of_forall (fun _ => mul_comm ..))
  have iY : IntegrableOn Y K := ((weightedPartial_integrable hQ hφ.continuous 0 a 0 b).mono_set
    hrect).congr_fun_ae (.of_forall (fun _ => mul_comm ..))
  have iA : IntegrableOn A K := (weighted_gradient_integrable hφ hP.continuous (1,0) hcmp).mono_set hrect
  have iB : IntegrableOn B K := (weighted_gradient_integrable hφ hQ.continuous (0,1) hcmp).mono_set hrect
  have ha : 0 ≤ a := le_min zero_le_one (by linarith [h₁.1])
  have hb : 0 ≤ b := le_min zero_le_one (by linarith [h₂.1])
  have Hrow := polygon_flux_row ha hb hs.le hP hφ
  have Hcol := polygon_flux_column ha hb hs.le hQ hφ
  change (∫ q in K, X q+A q) = _ at Hrow
  change (∫ q in K, Y q+B q) = _ at Hcol
  rw [integral_add iX iA] at Hrow
  rw [integral_add iY iB] at Hcol
  have gradEq : (fun q => (fderiv ℝ φ q) (S q)) =ᵐ[volume.restrict K] (fun q => A q+B q) := by
    filter_upwards [closedPolygon_derivatives eP,closedPolygon_derivatives eQ] with q hp hq
    rw [show S q = P q • ((1,0) : ℝ × ℝ)+Q q • ((0,1) : ℝ × ℝ) by
      ext <;> simp [← hp.1,← hq.1,S],map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine ⟨(iA.add iB).congr_fun_ae gradEq.symm,?_⟩
  have grad : (∫ q in K,(fderiv ℝ φ q) (S q)) = (∫ q in K,A q)+∫ q in K,B q := by
    rw [integral_congr_ae gradEq,integral_add iA iB]
  have deficit : (∫ q in K,(physicalRowDensity w h q+physicalColDensity w h q)*φ q) =
      3*(∫ q in K,φ q)-(∫ q in K,X q)-(∫ q in K,Y q) := by
    have iDiff : IntegrableOn (fun q => 3*φ q-X q) K := (hiφ.const_mul 3).sub iX
    rw [← integral_const_mul,← integral_sub (hiφ.const_mul 3) iX,← integral_sub iDiff iY]
    apply integral_congr_ae
    filter_upwards [closedPolygon_derivatives eP,closedPolygon_derivatives eQ] with q hp hq
    rw [physical_density_sum]
    change (3-dX (fun q => (S q).1) q-dY (fun q => (S q).2) q)*φ q=_
    rw [hp.2.1,hq.2.2]
    dsimp [X,Y]; ring
  have hdata := regular_physical_chart w h₁ h₂ hs hS hK hw
  have hdataC := regular_physical_chart (h:=h.swap) w h₂ h₁ (by rwa [hswap]) (by rwa [hswap])
    (by rwa [hswap]) (by rwa [hswap])
  obtain ⟨hrA,hrL,hrE⟩ := chart_integrabilities h₁.1 h₂.1 hdata
  obtain ⟨hcA,hcL,hcE⟩ := chart_integrabilities h₂.1 h₁.1 hdataC
  have hrI := (planar_integrabilities h₁.1 h₂.1 hφ.continuous hrA hrL hrE).1
  have hcI : IntervalIntegrable (C.boundary (fun q => φ q.swap)) volume 0 C.top := by
    dsimp only [C,S]
    rw [physical_field_transpose,physical_density_transpose]
    exact (planar_integrabilities h₂.1 h₁.1 (hφ.continuous.comp continuous_swap) hcA hcL hcE).1
  have ER := boundary_exit h₁.1 h₂.1 hP.continuous hφ.continuous eP hrI
  have EC := boundary_exit (h:=h.swap) (φ:=fun q => φ q.swap) h₂.1 h₁.1 hT.continuous
    (hφ.continuous.comp continuous_swap) eT' hcI
  change (∫ t in (0:ℝ)..R.top,R.boundary φ t) + _ = _ at ER
  change (∫ t in (0:ℝ)..C.top,C.boundary (fun q => φ q.swap) t) + _ = _ at EC
  rw [physicalLoser_eq_planar w h₁ h₂ hs hS hK hw hφ.continuous]
  change (φ (0,0)+(∫ t in (0:ℝ)..R.top,R.boundary φ t)+(∫ t in (0:ℝ)..C.top,C.boundary (fun q => φ q.swap) t) -
    (∫ q in K,(physicalRowDensity w h q+physicalColDensity w h q)*φ q)) +
    (∫ q in K,(fderiv ℝ φ q) (S q)) + 3*(∫ q in K,φ q) = _
  rw [deficit,grad]
  unfold polygonExit
  rw [← ER,← EC]
  dsimp only [R,C,physicalRows,fieldRows,rowEnd,polygonEnd,Q,a,b,s,sumValue,Prod.fst_swap,Prod.snd_swap,
    Prod.swap_prod_mk] at Hrow Hcol ⊢
  simp only [add_comm h.2 h.1] at Hrow Hcol ⊢
  linarith only [Hrow,Hcol]

theorem physical_loser_green (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h) ∧
      LowSigns (sumValue h) (activeWeight w (sumValue h)) dw)
    {φ : ℝ × ℝ → ℝ} (hφ : LipschitzWith 2 φ) :
    physicalLoser w h φ + (∫ q in losingPolygon h, (fderiv ℝ φ q) (field w h q)) +
      3*(∫ q in losingPolygon h, φ q) = polygonExit h (field w h) φ :=
  (physical_loser_green_pair w h₁ h₂ hs hS hK hw hφ).2

end
end ShiftedAuction.Rows
