import ShiftedAuction.PolygonIntegrals
import ShiftedAuction.CornerRectangle
import ShiftedAuction.CornerPolygon
import Mathlib.Tactic

/-! Weak integration by parts along horizontal and vertical segments of
the loser polygon. A locally Lipschitz continuation through each face
permits arbitrary Lipschitz tests and discontinuous derivative densities. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory Boundary

def polygonEnd (a s t : ℝ) := min a (s-t)

theorem polygon_rect_subset (a b s : ℝ) :
    polygon a b s ⊆ Icc 0 a ×ˢ Icc 0 b := by
  rintro ⟨x,t⟩ hq
  obtain ⟨hx,hx',ht,ht',_⟩ := polygon_mem.mp hq
  exact ⟨⟨hx.le,hx'⟩,⟨ht.le,ht'⟩⟩

def dX (P : ℝ × ℝ → ℝ) (q : ℝ × ℝ) := deriv (fun x => P (x,q.2)) q.1
def dY (P : ℝ × ℝ → ℝ) (q : ℝ × ℝ) := deriv (fun t => P (q.1,t)) q.2

theorem polygon_flux_row {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    {P φ : ℝ × ℝ → ℝ} (hP : LocallyLipschitz P) (hc : LipschitzWith 2 φ) :
    (∫ q in polygon a b s, (dX P q)*φ q + P q*(fderiv ℝ φ q) (1,0)) =
      ∫ t in (0:ℝ)..min b s, P (polygonEnd a s t,t)*φ (polygonEnd a s t,t) - P (0,t)*φ (0,t) := by
  have hvol : ∀ᵐ q : ℝ × ℝ, DifferentiableAt ℝ φ q := by
    rw [Measure.volume_eq_prod]; exact hc.ae_differentiableAt
  have heq : (fun q => dX P q*φ q+P q*(fderiv ℝ φ q) (1,0)) =ᵐ[volume]
      (fun q => dX P q*φ q+P q*dX φ q) := by
    filter_upwards [hvol] with q hq
    have hd := (hq.hasFDerivAt.comp_hasDerivAt q.1
      (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))).deriv
    change dX φ q = fderiv ℝ φ q (1,0) at hd
    rw [hd]
  have h₁ := (weightedPartial_first_integrable hP hc.continuous 0 a 0 b).mono_set (polygon_rect_subset a b s)
  have h₂ := (weightedPartial_first_integrable hc.locallyLipschitz hP.continuous 0 a 0 b).mono_set
    (polygon_rect_subset a b s)
  have hi₁ : IntegrableOn (fun q => dX P q*φ q) (polygon a b s) :=
    h₁.congr_fun_ae (.of_forall (fun _ => mul_comm ..))
  have hi : IntegrableOn (fun q => dX P q*φ q+P q*dX φ q) (polygon a b s) := hi₁.add h₂
  rw [integral_congr_ae (ae_restrict_of_ae heq),integral_polygon_rows ha hb hs hi]
  apply intervalIntegral.integral_congr
  intro t _
  let r := polygonEnd a s t
  have hswa : LocallyLipschitz (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (show ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) from contDiff_snd.prodMk contDiff_fst).locallyLipschitz
  have hp' := sliceAC (hP.comp hswa) t 0 r
  have hφ' := sliceAC (hc.locallyLipschitz.comp hswa) t 0 r
  exact hp'.integral_deriv_mul_eq_sub hφ'

theorem polygon_flux_column {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    {P φ : ℝ × ℝ → ℝ} (hP : LocallyLipschitz P) (hc : LipschitzWith 2 φ) :
    (∫ q in polygon a b s, (dY P q)*φ q + P q*(fderiv ℝ φ q) (0,1)) =
      ∫ x in (0:ℝ)..min a s, P (x,polygonEnd b s x)*φ (x,polygonEnd b s x) - P (x,0)*φ (x,0) := by
  have hvol : ∀ᵐ q : ℝ × ℝ, DifferentiableAt ℝ φ q := by
    rw [Measure.volume_eq_prod]; exact hc.ae_differentiableAt
  have heq : (fun q => dY P q*φ q+P q*(fderiv ℝ φ q) (0,1)) =ᵐ[volume]
      (fun q => dY P q*φ q+P q*dY φ q) := by
    filter_upwards [hvol] with q hq
    have hd := (hq.hasFDerivAt.comp_hasDerivAt q.2
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))).deriv
    change dY φ q = fderiv ℝ φ q (0,1) at hd
    rw [hd]
  have h₁ := (weightedPartial_integrable hP hc.continuous 0 a 0 b).mono_set (polygon_rect_subset a b s)
  have h₂ := (weightedPartial_integrable hc.locallyLipschitz hP.continuous 0 a 0 b).mono_set
    (polygon_rect_subset a b s)
  have hi₁ : IntegrableOn (fun q => dY P q*φ q) (polygon a b s) :=
    h₁.congr_fun_ae (.of_forall (fun _ => mul_comm ..))
  have hi : IntegrableOn (fun q => dY P q*φ q+P q*dY φ q) (polygon a b s) := hi₁.add h₂
  rw [integral_congr_ae (ae_restrict_of_ae heq),integral_polygon_columns ha hb hs hi]
  apply intervalIntegral.integral_congr
  intro x _
  exact (sliceAC hP x 0 (polygonEnd b s x)).integral_deriv_mul_eq_sub
    (sliceAC hc.locallyLipschitz x 0 (polygonEnd b s x))

end
end ShiftedAuction.Rows
