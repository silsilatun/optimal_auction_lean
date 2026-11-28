import ShiftedAuction.PolygonFamilies
import ShiftedAuction.HighPolygonChart
import ShiftedAuction.LowerPolygonChart
import Mathlib.Tactic

/-! The physical signed losing measure of the outer certificate is
nonpositive on continuous increasing tests. The constant mass is obtained
from the slice Green identity by testing with 1. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Menu

theorem regular_physical_chart (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h) ∧
      LowSigns (sumValue h) (activeWeight w (sumValue h)) dw) :
    ChartData h (fun q => (field w h q).1) (physicalRowDensity w h) := by
  let s := sumValue h
  have hp : h.1 ∈ Icc 0 s := ⟨h₁.1,by dsimp [s,sumValue]; linarith [h₂.1]⟩
  have he : (h.1,s-h.1) = h := by
    rcases h with ⟨x,y⟩
    change (x,x+y-x) = (x,y)
    congr 1; ring
  rcases lt_or_ge s (1/3) with hlo | hlo
  · obtain ⟨dw,hD,_⟩ := hw hlo
    have H := low_polygon_chart w hs hlo hp hD
    rwa [he] at H
  rcases lt_or_gt_of_ne hK with hmid | hhigh
  · have H := middle_polygon_chart (p:=h.1) w hlo hmid
    rwa [he] at H
  · exact high_polygon_chart w hhigh hS

theorem regular_physical_valid (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h) ∧
      LowSigns (sumValue h) (activeWeight w (sumValue h)) dw) : (physicalRows w h).Valid := by
  have hdata := regular_physical_chart w h₁ h₂ hs hS hK hw
  obtain ⟨hA,hL,hE⟩ := chart_integrabilities h₁.1 h₂.1 hdata
  exact fieldRows_valid h₁.1 h₂.1 hA hL hE (signed_regular_rows w h₁ h₂ hs hS hK hw)

theorem physicalLoser_nonpos_mono (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h) ∧
      LowSigns (sumValue h) (activeWeight w (sumValue h)) dw)
    (hzero : physicalLoser w h (fun _ => 1) = 0) {φ : ℝ × ℝ → ℝ}
    (hc : Continuous φ) (hm : Monotone φ) : physicalLoser w h φ ≤ 0 := by
  have hswap : sumValue h.swap = sumValue h := by dsimp [sumValue]; ring
  have hR := regular_physical_valid w h₁ h₂ hs hS hK hw
  have hC := regular_physical_valid (h:=h.swap) w h₂ h₁ (by rwa [hswap]) (by rwa [hswap])
    (by rwa [hswap]) (by rwa [hswap])
  rw [physicalLoser_eq_rows] at hzero ⊢
  exact rowColumnAction_nonpos _ _ hR hC hzero hc hm

theorem physicalLoser_nonpos (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h) ∧
      LowSigns (sumValue h) (activeWeight w (sumValue h)) dw)
    (hzero : physicalLoser w h (fun _ => 1) = 0) : LoserNonpos (physicalLoser w h) :=
  fun _ hc _ hm => physicalLoser_nonpos_mono w h₁ h₂ hs hS hK hw hzero hc hm

theorem reserve_outer_loser_nonpos {h : Bid} {V : Bid → Allocation}
    (hZ : interfaceLevel ≤ total h) (hS : total h < 2) (hk : total h ≠ 1) (hKn : total h ∉ interiorKnots)
    (hlaw : HasSliceLaw V (physicalLoser outerWeight (bidPoint h))) :
    LoserNonpos (physicalLoser outerWeight (bidPoint h)) :=
  physicalLoser_nonpos _ h.1.property h.2.property (by change 0 < total h; linarith [interfaceLevel_bounds.1])
    hS hk (fun hlo => finite_low_signs hZ hlo hKn) (mass_from_slice_law hlaw)

theorem physicalLoser_zero_on_loser (w : ℝ → ℝ) {z : Bid} {φ : ℝ × ℝ → ℝ}
    (hz : ∀ y : Bid, y ∈ loserPolygon z → φ (bidPoint y) = 0) :
    physicalLoser w (bidPoint z) φ = 0 := by
  apply losingAction_zero_on_closed z.1.property.1 z.2.property.1
  rintro ⟨x,t⟩ hq
  let y : Bid := (⟨x,hq.1.1,hq.1.2.trans (min_le_left ..)⟩,
    ⟨t,hq.2.1.1,hq.2.1.2.trans (min_le_left ..)⟩)
  exact hz y ((bid_mem_closedPolygon y z).1 hq)

theorem physicalLoser_eq_planar (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h) ∧
      LowSigns (sumValue h) (activeWeight w (sumValue h)) dw) {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) :
    physicalLoser w h φ = planarLosingAction h (field w h) (physicalRowDensity w h) (physicalColDensity w h) φ := by
  have hswap : sumValue h.swap = sumValue h := by dsimp [sumValue]; ring
  obtain ⟨hAR,hLR,hER⟩ := chart_integrabilities h₁.1 h₂.1 (regular_physical_chart w h₁ h₂ hs hS hK hw)
  have hC := regular_physical_chart (h:=h.swap) w h₂ h₁ (by rwa [hswap]) (by rwa [hswap])
    (by rwa [hswap]) (by rwa [hswap])
  obtain ⟨hAC,hLC,hEC⟩ := chart_integrabilities h₂.1 h₁.1 hC
  have hR := planar_integrabilities h₁.1 h₂.1 hc hAR hLR hER
  have hT := planar_integrabilities (φ:=fun q => φ q.swap) h₂.1 h₁.1 (hc.comp continuous_swap) hAC hLC hEC
  apply losingAction_eq_planar _ _ _ _ _ h₁.1 h₂.1 hR.1 hR.2.1
  · simpa only [physical_field_transpose,physical_density_transpose] using hT.1
  · simpa only [physical_field_transpose,physical_density_transpose] using hT.2.1
  · exact hR.2.2
  · apply integrableOn_losing_swap
    have eqd := congrFun (physical_density_transpose w h)
    exact hT.2.2.congr_fun (fun q _ => by
      change physicalRowDensity w h.swap q * φ q.swap = physicalColDensity w h q.swap * φ q.swap
      rw [← eqd q]
      rfl) (measurableSet_polygon ..)

end
end ShiftedAuction.Rows
