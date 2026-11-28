module

public import ShiftedAuction.CornerCell
public import ShiftedAuction.CornerPartition
import Mathlib.Tactic

/-! # The winner identity on the whole reserve trapezoid -/

namespace ShiftedAuction.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal

theorem cellLevelEdge_eq (v : ℝ × ℝ → ℝ) (lo hi k₁ k₂ : ℝ → ℝ) (s : ℝ) :
    cellLevelEdge v lo hi k₁ k₂ s =
      (k₁ s+k₂ s) * ∫ x in lo s..hi s, v (x,s-x) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (fun x => v (x,s-x))
    (a := (0:ℝ)) (b := 1) (hi s-lo s) (lo s)
  have scale : (hi s-lo s)*(∫ u in (0:ℝ)..1, v (cellPoint lo hi s u)) =
      ∫ x in lo s..hi s, v (x,s-x) := by simpa [cellPoint,smul_eq_mul] using h
  rw [cellLevelEdge, intervalIntegral.integral_const_mul]
  rw [← scale]
  ring

private theorem graphEdge_cont {v : ℝ × ℝ → ℝ} {f k₁ k₂ : ℝ → ℝ}
    (hv : Continuous v) (hf : ContDiff ℝ 2 f) (h₁ : Continuous k₁) (h₂ : Continuous k₂) :
    Continuous (cellGraphEdge v f k₁ k₂) := by
  have hf' := hf.continuous_deriv (by decide)
  unfold cellGraphEdge
  fun_prop

/-- For an opponent of total value `z`, this is the distributional
divergence identity on the entire physical winner trapezoid. Only the
inner and outer level segments contribute to the boundary. -/
theorem cornerWinnerBalance {e z Z : ℝ} (ht : 0 < max e z) (htZ : max e z < Z)
    (hZ : Z ≤ 1/3) {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    let t := max e z
    let W := levelCell t Z (fun _ => 0) id
    IntegrableOn (cornerPhysicalFlux Z e z v) W ∧ (∫ q in W, cornerPhysicalFlux Z e z v q) =
      levelTrace Z * (∫ x in (0:ℝ)..Z, v (x,Z-x)) -
      levelTrace t * (∫ x in (0:ℝ)..t, v (x,t-x)) -
      3 * ∫ q in W, v q := by
  let t := max e z
  let f := switchX t Z
  let g := fun s => s-f s
  let n : ℝ → ℝ := fun _ => 0
  let k := fun s => center s t
  let w := side Z
  let A := levelCell t Z n f
  let B := levelCell t Z f g
  let C := levelCell t Z g id
  let W := levelCell t Z n id
  let F := cornerPhysicalFlux Z e z v
  have hf : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (fun s : ℝ => (s*(1/t+3*(t-s)/2)-1)/(2*slopeGap t Z))
    fun_prop
  have hg : ContDiff ℝ 2 g := contDiff_id.sub hf
  have hn : ContDiff ℝ 2 n := contDiff_const
  have hw : ContDiff ℝ 1 w := by
    change ContDiff ℝ 1 (fun s : ℝ => -(1/Z)+3*(s-Z/2))
    fun_prop
  have hk : ContDiff ℝ 1 k := by dsimp [k,center]; fun_prop
  have hnn : ContDiff ℝ 1 n := contDiff_const
  have bound (s : ℝ) (hs : s ∈ Ioc t Z) : 0 ≤ f s ∧ f s ≤ g s ∧ g s ≤ s := by
    obtain ⟨hf₀,hf'⟩ := switchX_bounds ht htZ hZ hs.1.le hs.2
    change 0 ≤ switchX t Z s ∧ switchX t Z s ≤ s-switchX t Z s ∧ s-switchX t Z s ≤ s
    exact ⟨hf₀,by linarith,by linarith⟩
  let S := Icc (0:ℝ) Z ×ˢ Icc (0:ℝ) Z
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hAS : A ⊆ S := levelCell_subset_square fun s hs =>
    ⟨le_rfl,(bound s hs).2.1.trans (bound s hs).2.2⟩
  have hBS : B ⊆ S := levelCell_subset_square fun s hs => ⟨(bound s hs).1,(bound s hs).2.2⟩
  have hCS : C ⊆ S := levelCell_subset_square fun s hs =>
    ⟨(bound s hs).1.trans (bound s hs).2.1,le_rfl⟩
  have h₀w (s : ℝ) : HasDerivAt (fun s => n s + w s) 3 s := by
    have dk := (hasDerivAt_const s (-(1/Z))).add
      ((hasDerivAt_const s (3:ℝ)).mul ((hasDerivAt_id s).sub (hasDerivAt_const s (Z/2))))
    exact ((hasDerivAt_const s (0:ℝ)).add dk).congr_deriv (by ring)
  have hw₀ (s : ℝ) : HasDerivAt (fun s => w s+n s) 3 s := by simpa [add_comm] using h₀w s
  have hkk (s : ℝ) : HasDerivAt (fun s => k s+k s) 3 s := by
    have dk := (hasDerivAt_const s (-(1/(2*t)))).add
      ((hasDerivAt_const s (3:ℝ)).mul (((hasDerivAt_id s).div_const 2).sub
        (hasDerivAt_const s (t/4))))
    exact (dk.add dk).congr_deriv (by ring)
  have leftCell := cell_flux_boundary hv htZ.le hn hf hnn hw h₀w
    (fun s hs => (bound s hs).1) hS hAS
  have midCell := cell_flux_boundary hv htZ.le hf hg hk hk hkk
    (fun s hs => (bound s hs).2.1) hS hBS
  have rightCell := cell_flux_boundary hv htZ.le hg (contDiff_id (𝕜 := ℝ)) hw hnn hw₀
    (fun s hs => (bound s hs).2.2) hS hCS
  have split (H : ℝ × ℝ → ℝ) (hA : IntegrableOn H A) (hB : IntegrableOn H B)
      (hC : IntegrableOn H C) : (∫ q in W, H q) =
      (∫ q in A, H q) + (∫ q in B, H q) + ∫ q in C, H q := by
    have hab := levelCell_split (lo := n) (mid := f) (hi := g)
      (fun s hs => ⟨(bound s hs).1,(bound s hs).2.1⟩)
    have habInt : IntegrableOn H (levelCell t Z n g) := by rw [hab.1]; exact hA.union hB
    have top := integral_levelCell_split hg.continuous.measurable measurable_id
      (lo := n) (fun s hs => ⟨(bound s hs).1.trans (bound s hs).2.1, (bound s hs).2.2⟩) habInt hC
    rw [top, integral_levelCell_split hf.continuous.measurable hg.continuous.measurable
      (lo := n) (fun s hs => ⟨(bound s hs).1,(bound s hs).2.1⟩) hA hB]
  obtain ⟨ffA,ffB,ffC⟩ := corner_flux_branches_ae ht htZ hZ v
  have areaInt := hv.continuous.continuousOn.integrableOn_compact hS (μ := volume)
  have sumV := split v (areaInt.mono_set hAS) (areaInt.mono_set hBS) (areaInt.mono_set hCS)
  have iA := ((physicalFlux_integrable_compact hv hnn.continuous hw.continuous hS).mono_set hAS).congr_fun_ae ffA.symm
  have iB := ((physicalFlux_integrable_compact hv hk.continuous hk.continuous hS).mono_set hBS).congr_fun_ae ffB.symm
  have iC := ((physicalFlux_integrable_compact hv hw.continuous hnn.continuous hS).mono_set hCS).congr_fun_ae ffC.symm
  have sumF := split F iA iB iC
  have iW : IntegrableOn F W := by
    have top := levelCell_split (lo := n) (mid := g) (hi := id)
      (fun s hs => ⟨(bound s hs).1.trans (bound s hs).2.1,(bound s hs).2.2⟩)
    have bottom := levelCell_split (lo := n) (mid := f) (hi := g)
      (fun s hs => ⟨(bound s hs).1,(bound s hs).2.1⟩)
    change IntegrableOn F (levelCell t Z n id)
    rw [top.1,bottom.1]
    exact (iA.union iB).union iC
  refine ⟨iW,?_⟩
  change (∫ q in W, F q) = _
  rw [sumF, integral_congr_ae ffA, integral_congr_ae ffB, integral_congr_ae ffC,
    leftCell, midCell, rightCell]
  have lowerEq (s : ℝ) : cellGraphEdge v f n w s = cellGraphEdge v f k k s := by
    have hh := (corner_normal_flux ht htZ hZ s).1
    change (0-deriv f s*(0+w s))*v (f s,s-f s) =
      (k s-deriv f s*(k s+k s))*v (f s,s-f s)
    rw [zero_add]
    exact congrArg (fun r : ℝ => r*v (f s,s-f s)) hh
  have upperEq (s : ℝ) : cellGraphEdge v g k k s = cellGraphEdge v g w n s := by
    have hh := (corner_normal_flux ht htZ hZ s).2
    have d : deriv g s = 1 - deriv f s := ((hasDerivAt_id s).sub
      (hf.differentiable (by decide) s).hasDerivAt).deriv
    dsimp only [cellGraphEdge]
    rw [d]
    simp only [n,add_zero]
    rw [show k s - (1-deriv f s)*(k s+k s) = w s - (1-deriv f s)*w s from hh]
  have ng (s : ℝ) : cellGraphEdge v n n w s = 0 := by simp [n,cellGraphEdge]
  have ig (s : ℝ) : cellGraphEdge v id w n s = 0 := by simp [n,cellGraphEdge]
  simp_rw [ng,ig,lowerEq,upperEq,sub_zero,zero_sub]
  have il := (graphEdge_cont hv.continuous hf hk.continuous hk.continuous).intervalIntegrable
    (μ := volume) t Z
  have ir := (graphEdge_cont hv.continuous hg hw.continuous hnn.continuous).intervalIntegrable
    (μ := volume) t Z
  rw [intervalIntegral.integral_sub ir il, intervalIntegral.integral_neg]
  have f0 : f t = 0 := switchX_inner ht.ne'
  have fZ : f Z = Z/2 := switchX_outer ht htZ hZ
  have g0 : g t = t := by simp [g,f0]
  have gZ : g Z = Z/2 := by change Z-f Z = _; rw [fZ]; ring
  change f (max e z) = 0 at f0
  change g (max e z) = max e z at g0
  simp only [cellLevelEdge_eq, f0, fZ, g0, gZ, n, add_zero, zero_add, id_eq,
    intervalIntegral.integral_same, mul_zero]
  have hwt : w Z = levelTrace Z := by unfold w side levelTrace; ring
  have hkt : k t+k t = levelTrace t := by unfold k center levelTrace; field_simp [ht.ne']; ring
  have hcont : Continuous (fun x : ℝ => v (x,Z-x)) :=
    hv.continuous.comp (continuous_id.prodMk (continuous_const.sub continuous_id))
  have half := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Z/2)) (hcont.intervalIntegrable (μ := volume) (Z/2) Z)
  change _ = levelTrace Z * _ - levelTrace t * _ - 3 * ∫ q in W, v q
  rw [sumV,hwt,hkt,← half]
  dsimp only [t,A,B,C,n]
  ring

theorem cornerWinnerCertificate {e z Z : ℝ} (ht : 0 < max e z) (htZ : max e z < Z)
    (hZ : Z ≤ 1/3) {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    let t := max e z
    let W := levelCell t Z (fun _ => 0) id
    (∫ q in W,cornerPhysicalFlux Z e z v q) =
      levelTrace Z*(∫ x in (0:ℝ)..Z,v (x,Z-x))-levelTrace t*(∫ x in (0:ℝ)..t,v (x,t-x))-
      3*∫ q in W,v q := (cornerWinnerBalance ht htZ hZ hv).2

end
end
end ShiftedAuction.Boundary
