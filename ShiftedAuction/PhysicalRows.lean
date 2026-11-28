import ShiftedAuction.PolygonPairing
import ShiftedAuction.BlockDensity
import ShiftedAuction.TopFloor
import ShiftedAuction.MiddleField
import Mathlib.Tactic

/-! On each physical loser polygon we split the divergence deficit into two
coordinate densities. Within the corrected block each coordinate receives
half. Outside it we differentiate the corresponding field component. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Filter Topology

def physicalRowDensity (w : ℝ → ℝ) (h l : ℝ × ℝ) :=
  if rho l < 1/3 then physicalBlockDeficit w h l / 2
  else 3/2 - deriv (fun x => (field w h (x,l.2)).1) l.1

def physicalColDensity (w : ℝ → ℝ) (h l : ℝ × ℝ) :=
  if rho l < 1/3 then physicalBlockDeficit w h l / 2
  else 3/2 - deriv (fun t => (field w h (l.1,t)).2) l.2

theorem physical_density_sum (w : ℝ → ℝ) (h l : ℝ × ℝ) :
    physicalRowDensity w h l + physicalColDensity w h l = physicalBlockDeficit w h l := by
  unfold physicalRowDensity physicalColDensity
  split_ifs <;> unfold physicalBlockDeficit <;> ring

def physicalRows (w : ℝ → ℝ) (h : ℝ × ℝ) := fieldRows h (field w h) (physicalRowDensity w h)

def physicalLoser (w : ℝ → ℝ) (h : ℝ × ℝ) :=
  losingAction h (field w h) (physicalRowDensity w h) (physicalColDensity w h)

def topBaseSlope (h : ℝ × ℝ) (x : ℝ) := -outerKappa (h.1-x) +
  outerKappa (1-x)*topTailDerivative (2-sumValue h) (1-h.1)

theorem topBase_deriv (h : ℝ × ℝ) (t x : ℝ) :
    HasDerivAt (fun z => topBaseEntry h (z,t)) (topBaseSlope h x) x := by
  have hA := ((hasDerivAt_outerProfile (h.1-x)).comp x ((hasDerivAt_id x).const_sub h.1)).const_add
    (3*h.1/2-1/2)
  have hB := (hasDerivAt_outerProfile (1-x)).comp x ((hasDerivAt_id x).const_sub 1)
  have H := (((hA.add_const ((1-h.1)*outerKappa (h.2-t))).sub
    (hB.mul_const (topTailDerivative (2-sumValue h) (1-h.1)))).add_const
      (outerProfile (1-t)*(topTailDerivative (2-sumValue h) (1-h.2) -
        (2-sumValue h)*outerProfile (1-h.2)/outerPrimitive (2-sumValue h))))
  convert H using 1
  · rfl
  · dsimp [topBaseSlope]
    ring

theorem topBaseSlope_continuous (h : ℝ × ℝ) : Continuous (topBaseSlope h) := by
  unfold topBaseSlope
  exact (slope_continuous.comp (continuous_const.sub continuous_id)).neg.add
    ((slope_continuous.comp (continuous_const.sub continuous_id)).mul continuous_const)

theorem top_row_density_f1 (w : ℝ → ℝ) {h : ℝ × ℝ} {x t : ℝ}
    (hs : 1 < sumValue h) (hS : sumValue h < 2) (hR : x+t < 5/3) :
    physicalRowDensity w h (x,t) = 3/2-topBaseSlope h x := by
  have he : (fun u => (field w h (u,t)).1) =ᶠ[𝓝 x] (fun u => topBaseEntry h (u,t)) := by
    filter_upwards [gt_mem_nhds (show x < 5/3-t by linarith)] with u hu
    exact top_field_first w hs hS (by dsimp [rho,sumValue]; linarith)
  rw [physicalRowDensity,if_neg (by dsimp [rho,sumValue]; linarith)]
  rw [((topBase_deriv h t x).congr_of_eventuallyEq he).deriv]

theorem top_row_density_nonneg (w : ℝ → ℝ) {h : ℝ × ℝ} {x t : ℝ}
    (h₁ : h.1 ≤ 1) (h₂ : h.2 ≤ 1) (hx : x ≤ 1) (ht : t ≤ 1)
    (hs : 1 < sumValue h) (hS : sumValue h < 2) (hl : x+t ≤ sumValue h)
    (hK : x+t ≠ 5/3) : 0 ≤ physicalRowDensity w h (x,t) := by
  rcases lt_or_gt_of_ne hK with hr | hr
  · rw [top_row_density_f1 w hs hS hr]
    have hBr := topTail_bounds (sub_pos.mpr hS) (show 2-sumValue h ≤ 1 by linarith)
      (sub_nonneg.mpr h₁) (show 1-h.1 ≤ 2-sumValue h by dsimp [sumValue]; linarith)
    unfold topBaseSlope
    linarith only [outerKappa_floor (h.1-x),
      mul_nonpos_of_nonpos_of_nonneg (profileSlope_nonpos (1-x)) hBr.1]
  · have hR : rho (x,t) < 1/3 := by dsimp [rho,sumValue]; linarith
    rw [physicalRowDensity,if_pos hR]
    linarith only [physical_block_lower w h (x,t) h₁ h₂ hx ht hS hl hR]

/-- The pure part of a row telescopes all the way to the block entry,
including the endpoint where only a one-sided derivative is available. -/
theorem top_preblock_integral (w : ℝ → ℝ) {h : ℝ × ℝ} {r t : ℝ}
    (hs : 1 < sumValue h) (hS : sumValue h < 2) (hr : 0 ≤ r) (hrt : r+t ≤ 5/3) :
    IntervalIntegrable (fun x => physicalRowDensity w h (x,t)) volume 0 r ∧
      (∫ x in (0:ℝ)..r, physicalRowDensity w h (x,t)) =
        3/2*r-(field w h (r,t)).1+(field w h (0,t)).1 := by
  let g : ℝ → ℝ := fun x => 3/2-topBaseSlope h x
  have he : EqOn (fun x => physicalRowDensity w h (x,t)) g (Ioo 0 r) :=
    fun x hx => top_row_density_f1 w hs hS (by linarith [hx.2])
  have hi : IntervalIntegrable g volume 0 r :=
    (continuous_const.sub (topBaseSlope_continuous h)).intervalIntegrable ..
  refine ⟨hi.congr_uIoo (by rw [uIoo_of_le hr]; exact he.symm),?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hr he]
  have hd (x : ℝ) : HasDerivAt (fun u => 3/2*u-topBaseEntry h (u,t)) (g x) x := by
    convert (((hasDerivAt_id x).const_mul (3/2)).sub (topBase_deriv h t x)) using 1
    · rfl
    · dsimp [g]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  have htR := top_field_first (h:=h) (l:=(r,t)) w hs hS (by dsimp [rho,sumValue]; linarith)
  have ht0 := top_field_first (h:=h) (l:=(0,t)) w hs hS (by dsimp [rho,sumValue]; linarith)
  change (field w h (r,t)).1 = topBaseEntry h (r,t) at htR
  change (field w h (0,t)).1 = topBaseEntry h (0,t) at ht0
  rw [htR,ht0]
  ring

end
end ShiftedAuction.Rows
