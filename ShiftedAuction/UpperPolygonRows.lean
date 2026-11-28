import ShiftedAuction.PhysicalRows
import ShiftedAuction.TopRows
import Mathlib.Tactic

/-! The uncorrected upper family, 1 < s ≤ 5/3, has three possible
horizontal endpoints. Each uses its actual face, tie, or right trace. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField

theorem upper_physical_face (w : ℝ → ℝ) {h : ℝ × ℝ} {t : ℝ}
    (hs : 1 < sumValue h) (hS : sumValue h ≤ 5/3) (hy : h.2 ≤ 1)
    (hface : h.1+1/3 < 1) (hlo : h.1+1/3+t ≤ sumValue h) :
    (field w h (h.1+1/3,t)).1 = 3/2*h.1 := by
  have hσ : 1/3 ≤ 2-sumValue h := by linarith
  have hB : 1/3 ≤ 1-h.1 := by linarith
  have hT : 1/3 ≤ 1-t := by dsimp [sumValue] at hlo; linarith
  have hY : 1/3 ≤ h.2-t := by dsimp [sumValue] at hlo; linarith
  have hBr : topTailDerivative (2-sumValue h) (1-h.1) = 0 := by
    simp [topTailDerivative,tail,primitive_plateau hσ,primitive_plateau hB,profile_zero_on_plateau hσ]
    <;> norm_num
  rw [top_field_first w hs (by linarith) (by dsimp [rho,sumValue]; dsimp [sumValue] at hlo hS; linarith)]
  simp only [Prod.fst,Prod.snd,show h.1-(h.1+1/3)= -(1/3:ℝ) by ring,
    show outerProfile (-(1/3:ℝ)) = 1/2 by norm_num [outerProfile,bandProfile],
    slope_zero_on_plateau hY,hBr,profile_zero_on_plateau hT,mul_zero,zero_mul]
  ring

theorem upper_physical_row (w : ℝ → ℝ) {h : ℝ × ℝ} {t : ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 1 < sumValue h) (hS : sumValue h ≤ 5/3)
    (ht : t ∈ Icc 0 (physicalRows w h).top) :
    let R := physicalRows w h
    0 ≤ R.stop t ∧ 0 ≤ R.edge t ∧ 0 ≤ R.mass t ∧
      IntervalIntegrable (R.density t) volume 0 (R.stop t) ∧
      0 ≤ᵐ[volume.restrict (Ioc 0 (R.stop t))] R.density t := by
  let r := rowEnd h.1 (sumValue h) t
  change t ∈ Icc 0 (min (min 1 (h.2+1/3)) (sumValue h)) at ht
  have ht₁ : t ≤ 1 := ht.2.trans ((min_le_left ..).trans (min_le_left ..))
  have ht₂ : t ≤ h.2+1/3 := ht.2.trans ((min_le_left ..).trans (min_le_right ..))
  have hr : 0 ≤ r := le_min (le_min zero_le_one (by linarith [h₁.1]))
    (sub_nonneg.mpr (ht.2.trans (min_le_right ..)))
  have hr₁ : r ≤ 1 := (min_le_left (min 1 (h.1+1/3)) (sumValue h-t)).trans (min_le_left ..)
  have hrL : r+t ≤ sumValue h := by dsimp [r,rowEnd]; linarith only [min_le_right (min 1 (h.1+1/3)) (sumValue h-t)]
  have hS' : sumValue h < 2 := by linarith
  have hd := top_preblock_integral w hs hS' hr (hrL.trans hS)
  have hedge : 0 ≤ (physicalRows w h).edge t := by
    change 0 ≤ edgeCharge h.1 (sumValue h) t (fun x => (field w h (x,t)).1)
    rw [edgeCharge]
    split_ifs with HH
    · exact middle_right_edge w hs hS (by linarith [HH.2]) h₁.2 HH.1
    · exact le_rfl
  refine ⟨hr,hedge,?_,hd.1,?_⟩
  · change 0 ≤ (∫ x in (0:ℝ)..r, physicalRowDensity w h (x,t)) -
      (field w h (0,t)).1 + edgeCharge h.1 (sumValue h) t (fun x => (field w h (x,t)).1)
    rw [hd.2,edgeCharge]
    split_ifs with hh
    · have hEnd : r = 1 := by rw [show r=rowEnd h.1 (sumValue h) t from rfl,rowEnd,min_eq_left hh.1,min_eq_left hh.2]
      rw [hEnd]; linarith
    · by_cases hf : h.1+1/3 < 1 ∧ h.1+1/3 ≤ sumValue h-t
      · have hEnd : r = h.1+1/3 := by dsimp [r,rowEnd]; rw [min_eq_right hf.1.le,min_eq_left hf.2]
        rw [hEnd,upper_physical_face w hs hS h₂.2 hf.1 (by linarith [hf.2])]; linarith
      · have hEnd : r = sumValue h-t := by
          dsimp [r,rowEnd]
          apply min_eq_right
          by_contra! hn
          grind
        have hx : |h.1-r| ≤ 1/3 := by
          rw [abs_le]
          have hir : r ≤ h.1+1/3 := (min_le_left (min 1 (h.1+1/3)) (sumValue h-t)).trans (min_le_right ..)
          dsimp [sumValue] at hEnd
          constructor <;> linarith
        have H := field_top_tie (x:=h.1) (y:=h.2) (a:=r) (b:=t) w h₁.2 h₂.2 hr₁ ht₁ hs hS
          (by dsimp [sumValue] at hEnd; linarith) hx
        linarith
  · change (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 r)] (fun x => physicalRowDensity w h (x,t))
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (s:=Ioc 0 r) (Measure.ae_ne (volume : Measure ℝ) (5/3-t))] with x hx hne
    exact top_row_density_nonneg w h₁.2 h₂.2 (hx.2.trans hr₁) ht₁ hs hS'
      (by linarith [hx.2]) (by intro he; apply hne; linarith)

end
end ShiftedAuction.Rows
