import ShiftedAuction.CornerGluing
import ShiftedAuction.NoSale
import Mathlib.Tactic

/-! # The no-sale triangle and the inner slice for a low opponent -/

namespace ShiftedAuction.Boundary
noncomputable section
open MeasureTheory Set
open scoped NNReal

/-- Flux of the constant no-sale field. The two axes have the opposite
orientation to the reserve segment. -/
theorem noSale_triangle_flux (c : ℝ) {e : ℝ} (he : 0 ≤ e)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    (∫ q in levelCell 0 e (fun _ => 0) id,
      physicalFlux v (fun _ => -c) (fun _ => -c) q) =
      c * (∫ t in (0:ℝ)..e, v (t,0)+v (0,t)) -
      2*c * ∫ x in (0:ℝ)..e, v (x,e-x) := by
  let n : ℝ → ℝ := fun _ => 0
  let w : ℝ → ℝ := fun _ => -c
  have h := cell_flux_boundary hv he (lo := n) (hi := id) (k₁ := w) (k₂ := w)
    contDiff_const contDiff_id contDiff_const contDiff_const
    (fun s => hasDerivAt_const s (-c + -c)) (fun _ hs => hs.1.le)
    (isCompact_Icc.prod isCompact_Icc)
    (levelCell_subset_square (a := 0) (b := e) (lo := n) (hi := id) (fun _ _ => ⟨le_rfl,le_rfl⟩))
  rw [h]
  have hedge (s : ℝ) : cellGraphEdge v id w w s - cellGraphEdge v n w w s =
      c*(v (s,0)+v (0,s)) := by
    simp [w,n,cellGraphEdge]
    <;> ring
  simp_rw [hedge]
  rw [intervalIntegral.integral_const_mul]
  simp only [cellLevelEdge_eq, w, n, id_eq, intervalIntegral.integral_same, mul_zero, zero_mul]
  ring

theorem levelTrace_reserve (c : ℝ) : levelTrace (reserve c) = -2*c := by
  have h := centralEntry_at_reserve c
  have he := (reserve_pos c).ne'
  unfold levelTrace centralEntry at *
  field_simp [he] at h ⊢
  linarith

/-- For a fixed opponent below the reserve, the inner part of the slice
identity is exact. The only term left at the outer interface is its radial
level flux. -/
theorem lowOpponent_innerSlice {c z Z : ℝ} (hz : z ≤ reserve c)
    (heZ : reserve c < Z) (hZ : Z ≤ 1/3) {v : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hv : LipschitzWith L v) :
    let e := reserve c
    let T := levelCell 0 e (fun _ => 0) id
    let W := levelCell e Z (fun _ => 0) id
    (∫ q in T, physicalFlux v (fun _ => -c) (fun _ => -c) q) +
      (∫ q in W, cornerPhysicalFlux Z e z v q) + noSaleAction c e v =
      v (0,0) + levelTrace Z * (∫ x in (0:ℝ)..Z, v (x,Z-x)) -
      3*((∫ q in T, v q) + ∫ q in W, v q) := by
  have hm : max (reserve c) z = reserve c := max_eq_left hz
  have hw := cornerWinnerCertificate (e := reserve c) (z := z) (Z := Z)
    (by simpa only [hm] using reserve_pos c) (by simpa only [hm] using heZ) hZ hv
  dsimp only at hw ⊢
  rw [hm,levelTrace_reserve] at hw
  rw [hw,noSale_triangle_flux c (reserve_pos c).le hv]
  unfold noSaleAction
  ring

end
end ShiftedAuction.Boundary
