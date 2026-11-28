import ShiftedAuction.PhysicalRows
import ShiftedAuction.MiddleRowMass
import Mathlib.Tactic

/-! The only interior break of a middle-strip row occurs at x=s−1/3.
Integrating each of the two polynomial pieces identifies its mass on both
a face-ended and a tie-ended row. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Filter Topology

theorem middle_physical_row (w : ℝ → ℝ) {s p t : ℝ}
    (hs : 1/3 ≤ s) (hS : s < 1) (hp : p ∈ Icc 0 s)
    (ht : t ∈ Icc 0 (physicalRows w (p,s-p)).top) :
    let R := physicalRows w (p,s-p)
    0 ≤ R.stop t ∧ 0 ≤ R.edge t ∧ 0 ≤ R.mass t ∧
      IntervalIntegrable (R.density t) volume 0 (R.stop t) ∧
      0 ≤ᵐ[volume.restrict (Ioc 0 (R.stop t))] R.density t := by
  let h : ℝ × ℝ := (p,s-p)
  let r := rowEnd p s t
  let d := fun x => physicalRowDensity w h (x,t)
  let F := fun x => 3*p/2-1/2 - stripLevelDerivative s p x +
    stripLevelDerivative s (s-p) t + stripPositionDerivative s (s-p) t
  have hsum : sumValue h = s := by simp [sumValue,h]
  change t ∈ Icc 0 (min (min 1 (s-p+1/3)) (p+(s-p))) at ht
  rw [add_sub_cancel] at ht
  have he : (physicalRows w h).stop t = r := by
    change rowEnd p (p+(s-p)) t = r
    rw [add_sub_cancel]
  have ht₁ : t ≤ s := ht.2.trans (min_le_right ..)
  have ht₂ : t ≤ s-p+1/3 := ht.2.trans ((min_le_left ..).trans (min_le_right ..))
  have hr : 0 ≤ r := le_min (le_min zero_le_one (by linarith [hp.1])) (sub_nonneg.mpr ht₁)
  have hr₁ : r ≤ s-t := min_le_right ..
  have hr₂ : r ≤ p+1/3 := (min_le_left (min 1 (p+1/3)) (s-t)).trans (min_le_right ..)
  have he0 : (physicalRows w h).edge t = 0 := by
    simp only [physicalRows,fieldRows,h,add_sub_cancel,edgeCharge,
      ite_eq_right (show ¬(1≤p+1/3 ∧ 1≤s-t) by intro H; linarith [H.2,ht.1])]
  have hF (x : ℝ) (hx : x+t ≤ 5/3) : (field w h (x,t)).1=F x := by
    rw [middle_field_first w (by rwa [hsum]) (by rwa [hsum]) (by dsimp [rho,sumValue]; linarith),hsum]
  have hDer (x : ℝ) (hx : x ≤ s) (hne : s-x ≠ 1/3) : HasDerivAt F (-middleMixed s p x) x :=
    ((((derivative_row (p:=p) hx hne).const_sub (3*p/2-1/2)).add_const
      (stripLevelDerivative s (s-p) t)).add_const (stripPositionDerivative s (s-p) t))
  have hd (x : ℝ) (hx : x ≤ r) (hne : s-x ≠ 1/3) : d x = 3/2+middleMixed s p x := by
    have hnear : (fun v => (field w h (v,t)).1) =ᶠ[𝓝 x] F := by
      filter_upwards [gt_mem_nhds (show x < 5/3-t by linarith)] with v hv
      exact hF v (by linarith)
    dsimp only [d,physicalRowDensity,Prod.fst,Prod.snd]
    rw [if_neg (by dsimp [rho,sumValue]; linarith),((hDer x (by linarith [ht.1]) hne).congr_of_eventuallyEq hnear).deriv,
      sub_neg_eq_add]
  have hd_ae : d =ᵐ[volume.restrict (uIoc 0 r)] middleRowDensity s p := by
    rw [uIoc_of_le hr]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (s:=Ioc 0 r) (Measure.ae_ne (volume : Measure ℝ) (s-1/3))] with x hx hne
    exact hd x hx.2 (by intro he; apply hne; linarith)
  have hI := (middle_density_integrable s p 0 r).congr_ae hd_ae.symm
  change (0 ≤ (physicalRows w h).stop t) ∧ (0 ≤ (physicalRows w h).edge t) ∧
    0 ≤ rowMass ((physicalRows w h).stop t) ((field w h (0,t)).1) ((physicalRows w h).edge t) d ∧
    IntervalIntegrable d volume 0 ((physicalRows w h).stop t) ∧ _
  rw [he,he0]
  refine ⟨hr,le_rfl,?_,hI,?_⟩
  · unfold rowMass
    rw [intervalIntegral.integral_congr_ae_restrict hd_ae]
    exact middle_row_mass_nonneg w hs hS hp ⟨ht.1,ht₁⟩ ht₂
  · change (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 r)] d
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (s:=Ioc 0 r) (Measure.ae_ne (volume : Measure ℝ) (s-1/3))] with x hx hne
    change (0:ℝ)≤d x
    rw [hd x hx.2 (by intro he; apply hne; linarith)]
    linarith only [middle_row_deficit (x:=x) hs hp.1 hp.2 (by linarith [hx.2,ht.1])]

end
end ShiftedAuction.Rows
