import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ShiftedAuction.LowDensity

/-! Row and column tests for the signed loser measure in §§3 and 5. -/

open MeasureTheory Set

namespace ShiftedAuction.Rows
noncomputable section

/-- The endpoint charge is zero on a face or tie and equals the excess trace on a right edge. -/
def rowMass (r left edge : ℝ) (d : ℝ → ℝ) : ℝ := (∫ x in 0..r, d x) - left + edge

def testedRow (r left edge : ℝ) (d g : ℝ → ℝ) : ℝ :=
  left * g 0 - edge * g r - ∫ x in 0..r, d x * g x

/-- Each tested row is nonpositive for a monotone utility normalized at the origin.
The row starts at a utility g(0) which can be positive at nonzero height. -/
theorem testedRow_nonpos {r left edge : ℝ} {d g : ℝ → ℝ}
    (hr : 0 ≤ r) (hd : IntervalIntegrable d volume 0 r) (hd0 : ∀ x ∈ Icc 0 r, 0 ≤ d x)
    (hcont : ContinuousOn g (uIcc 0 r)) (hg : MonotoneOn g (Icc 0 r))
    (hg0 : 0 ≤ g 0) (hb : 0 ≤ edge) (hm : 0 ≤ rowMass r left edge d) :
    testedRow r left edge d g ≤ 0 := by
  have hx0 := left_mem_Icc.mpr hr
  have integralLB : (∫ x in 0..r, d x) * g 0 ≤ ∫ x in 0..r, d x * g x := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hr (hd.mul_continuousOn continuousOn_const)
      (hd.mul_continuousOn hcont)
    intro x hx
    exact mul_le_mul_of_nonneg_left (hg hx0 hx hx.1) (hd0 x hx)
  have hedge := mul_le_mul_of_nonneg_left (hg hx0 (right_mem_Icc.mpr hr) hr) hb
  have H := mul_nonneg hm hg0
  unfold rowMass at H
  unfold testedRow
  linarith only [integralLB, hedge, show
    0 ≤ (∫ x in 0..r, d x)*g 0 - left*g 0 + edge*g 0 by linarith only [H]]

/-- Subtracting the value at the origin shifts a tested row by the mass of that row. -/
theorem testedRow_sub_const (r left edge k : ℝ) (d g : ℝ → ℝ)
    (hd : IntervalIntegrable d volume 0 r) (hg : ContinuousOn g (uIcc 0 r)) :
    testedRow r left edge d (fun x => g x - k) =
      testedRow r left edge d g + rowMass r left edge d * k := by
  unfold testedRow rowMass
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (hd.mul_continuousOn hg) (hd.mul_continuousOn continuousOn_const),
    intervalIntegral.integral_mul_const]
  ring

/-- Reassemble the two families of *unnormalized* tests and the unit atom. If their
mass cancels, the constant value of the test at the origin cancels with it. -/
theorem loser_pairing_nonpos {tr tc k : ℝ} (row col massR massC : ℝ → ℝ)
    (hr : 0 ≤ tr) (hc : 0 ≤ tc)
    (hiR : IntervalIntegrable row volume 0 tr) (hiC : IntervalIntegrable col volume 0 tc)
    (hmR : IntervalIntegrable massR volume 0 tr) (hmC : IntervalIntegrable massC volume 0 tc)
    (hR : ∀ᵐ t ∂volume.restrict (Ioc 0 tr), row t + massR t * k ≤ 0)
    (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 tc), col t + massC t * k ≤ 0)
    (hmass : (∫ t in 0..tr, massR t) + (∫ t in 0..tc, massC t) = 1) :
    k + (∫ t in 0..tr, row t) + (∫ t in 0..tc, col t) ≤ 0 := by
  have H₁ : (∫ t in 0..tr, row t + massR t*k) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hr]
    exact integral_nonpos_of_ae hR
  have H₂ : (∫ t in 0..tc, col t + massC t*k) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hc]
    exact integral_nonpos_of_ae hC
  rw [intervalIntegral.integral_add hiR (hmR.mul_continuousOn continuousOn_const),
    intervalIntegral.integral_mul_const] at H₁
  rw [intervalIntegral.integral_add hiC (hmC.mul_continuousOn continuousOn_const),
    intervalIntegral.integral_mul_const] at H₂
  nlinarith only [H₁, H₂, congrArg (fun z : ℝ => z*k) hmass]

/-- Integrate the normalized row and column tests with their own extents. -/
theorem rows_columns_nonpos {tRow tCol : ℝ} {row col : ℝ → ℝ}
    (hR : 0 ≤ tRow) (hC : 0 ≤ tCol)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc 0 tRow), row t ≤ 0)
    (hc : ∀ᵐ t ∂volume.restrict (Ioc 0 tCol), col t ≤ 0) :
    (∫ t in 0..tRow, row t) + (∫ t in 0..tCol, col t) ≤ 0 := by
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hC]
  exact add_nonpos (integral_nonpos_of_ae hr) (integral_nonpos_of_ae hc)

/-- Telescoping the pure density 3/2−∂₁S₁ along a row. -/
theorem pure_mass (r edge : ℝ) {S : ℝ → ℝ} (hS : AbsolutelyContinuousOnInterval S 0 r) :
    rowMass r (S 0) edge (fun x => 3/2 - deriv S x) = 3/2*r - S r + edge := by
  unfold rowMass
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 3/2)
    (g := deriv S) (continuous_const.intervalIntegrable ..) hS.intervalIntegrable_deriv,
    hS.integral_deriv_eq_sub, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- The right-edge trace pays for the boundary charge exactly. -/
theorem pure_right (S : ℝ → ℝ) (hS : AbsolutelyContinuousOnInterval S 0 1) :
    rowMass 1 (S 0) (S 1-1) (fun x => 3/2-deriv S x) = 1/2 := by
  rw [pure_mass _ _ hS]
  ring

theorem pure_face (h : ℝ) (S : ℝ → ℝ) (hS : AbsolutelyContinuousOnInterval S 0 (h+1/3))
    (hface : S (h+1/3) = 3/2*h) :
    rowMass (h+1/3) (S 0) 0 (fun x => 3/2-deriv S x) = 1/2 := by
  rw [pure_mass _ _ hS, hface]
  ring

theorem pure_tie (r h G : ℝ) (S : ℝ → ℝ) (hS : AbsolutelyContinuousOnInterval S 0 r)
    (hend : S r = 3/2*h - 1/2 + G) :
    rowMass r (S 0) 0 (fun x => 3/2-deriv S x) = 1/2 - 3/2*(h-r) - G := by
  rw [pure_mass _ _ hS, hend]
  ring

def rowEnd (h s t : ℝ) : ℝ := min (min 1 (h+1/3)) (s-t)

def edgeCharge (h s t : ℝ) (S : ℝ → ℝ) : ℝ :=
  if 1 ≤ h+1/3 ∧ 1 ≤ s-t then S 1 - 1 else 0

/-- Actual geometry of the three possible endpoints of a pure row of the loser polygon. -/
theorem pure_row_nonneg (h s t : ℝ) (S : ℝ → ℝ)
    (hS : AbsolutelyContinuousOnInterval S 0 (rowEnd h s t))
    (hface : h+1/3 < 1 → h+1/3 ≤ s-t → S (h+1/3) = 3/2*h)
    (htie : s-t ≤ min 1 (h+1/3) → S (s-t) ≤ 3/2*(s-t)) :
    0 ≤ rowMass (rowEnd h s t) (S 0) (edgeCharge h s t S) (fun x => 3/2-deriv S x) := by
  rw [pure_mass _ _ hS]
  by_cases hr : 1 ≤ h+1/3 ∧ 1 ≤ s-t
  · rw [rowEnd, min_eq_left hr.1, min_eq_left hr.2, edgeCharge, if_pos hr]
    linarith
  · rw [edgeCharge, if_neg hr, add_zero]
    by_cases hf : h+1/3 < 1 ∧ h+1/3 ≤ s-t
    · have he : rowEnd h s t = h+1/3 := by rw [rowEnd, min_eq_right hf.1.le, min_eq_left hf.2]
      rw [he, hface hf.1 hf.2]; linarith
    · have he : s-t ≤ min 1 (h+1/3) := by by_contra! hn; grind
      rw [rowEnd, min_eq_right he]
      linarith [htie he]

/-- At the finite-reserve interface the row density is the actual blended profile of §7.
Only the row mass and endpoint trace remain after applying its proven sign. -/
theorem interface_test_nonpos {s p r left edge : ℝ} (g : ℝ → ℝ)
    (hz : interfaceLevel ≤ s) (hs : s ≤ 11/80) (hp : 0 ≤ p) (hps : p ≤ s)
    (hr : 0 ≤ r) (hrs : r ≤ s)
    (hg : ContinuousOn g (uIcc 0 r)) (hmono : MonotoneOn g (Icc 0 r))
    (hg0 : 0 ≤ g 0) (hb : 0 ≤ edge)
    (hd : IntervalIntegrable (fun x => 3/2 + interfaceWeight s * stripDensity s p x +
      deriv interfaceWeight s * stripWeightDerivative s p x) volume 0 r)
    (hm : 0 ≤ rowMass r left edge (fun x => 3/2 + interfaceWeight s * stripDensity s p x +
      deriv interfaceWeight s * stripWeightDerivative s p x)) :
    testedRow r left edge (fun x => 3/2 + interfaceWeight s * stripDensity s p x +
      deriv interfaceWeight s * stripWeightDerivative s p x) g ≤ 0 :=
  testedRow_nonpos hr hd
    (fun x hx => interface_row_density_nonneg hz hs hp hps hx.1 (hx.2.trans hrs)) hg hmono hg0 hb hm

/-- For radial winners the tie margin is nonnegative directly on the triangle.
Here p and q are the first coordinates of the winner and tied opponent. -/
theorem radial_tie_nonneg {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s)
    (hsmall : s ≤ 1/3) :
    0 ≤ 1/2 - 3/2*(p-q) - (1/2-p/s^2) := by
  have hsq : 0 < s^2 := sq_pos_of_pos hs
  have ht : 0 < 1-3/2*s^2 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hsmall)]
  calc
    0 ≤ (p*(1-3/2*s^2) + (3/2)*q*s^2)/s^2 :=
      div_nonneg (add_nonneg (mul_nonneg hp ht.le) (mul_nonneg (mul_nonneg (by norm_num) hq) hsq.le)) hsq.le
    _ = _ := by field_simp; ring

/-- Trace at the entry into the top block, as decomposed in Lemma 'the partial row sum'. -/
theorem top_entry_sign {psi u₁ κ P₁ bracket P₂ beta : ℝ} (hψ : 0 ≤ psi) (hu : 0 ≤ u₁)
    (hκ : κ ≤ 0) (hp₁ : 0 ≤ P₁) (hb : 0 ≤ bracket) (hp₂ : 0 ≤ P₂) (hβ : beta ≤ 0) :
    0 ≤ psi - u₁*κ + P₁*bracket - P₂*beta := by
  linarith [mul_nonpos_of_nonneg_of_nonpos hu hκ, mul_nonneg hp₁ hb,
    mul_nonpos_of_nonneg_of_nonpos hp₂ hβ]

/-- For a top winner with t≥2/3, the row meets the block at 5/3−t and ends at min(1,s−t).
Telescoping stops at the entry; no trace on the far end of the block is used. -/
theorem top_partial_row {s t edge : ℝ} (hs : 5/3 ≤ s) (ht : t ∈ Icc (2/3:ℝ) 1)
    (S d : ℝ → ℝ)
    (hS : AbsolutelyContinuousOnInterval S 0 (5/3-t))
    (hi : IntervalIntegrable d volume 0 (5/3-t))
    (hj : IntervalIntegrable d volume (5/3-t) (min 1 (s-t)))
    (hpre : ∀ x ∈ Ioo 0 (5/3-t), d x = 3/2-deriv S x)
    (hblock : ∀ x ∈ Ioc (5/3-t) (min 1 (s-t)), 0 ≤ d x)
    (hentry : 0 ≤ 3/2*(5/3-t)-S (5/3-t)) (hedge : 0 ≤ edge) :
    0 ≤ rowMass (min 1 (s-t)) (S 0) edge d := by
  let b := 5/3-t
  let r := min 1 (s-t)
  have hb : 0 ≤ b := by dsimp [b]; linarith [ht.2]
  have hbr : b ≤ r := le_min (by dsimp [b]; linarith [ht.1]) (by dsimp [b]; linarith)
  have hpre' : (∫ x in 0..b, d x) = ∫ x in 0..b, 3/2-deriv S x :=
    intervalIntegral.integral_congr_Ioo_of_le hb hpre
  have hpost : 0 ≤ ∫ x in b..r, d x := by
    rw [intervalIntegral.integral_of_le hbr]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono hblock)
  have hmass := pure_mass b 0 hS
  unfold rowMass at *
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj, hpre']
  change 0 ≤ (∫ x in 0..b, 3/2-deriv S x) + (∫ x in b..r, d x) - S 0 + edge
  change 0 ≤ 3/2*b - S b at hentry
  linarith

end
end ShiftedAuction.Rows
