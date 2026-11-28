import ShiftedAuction.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Per-item dominance and integration of the two bidders' common virtual field. -/
open MeasureTheory
namespace ShiftedAuction

/-- The two bidders' virtual values for one item. -/
def itemCeiling (a b : ℝ) := max 0 (max a b)

theorem item_bound {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    x*a + y*b ≤ itemCeiling a b := by
  let m := itemCeiling a b
  have hm : 0 ≤ m := le_max_left _ _
  have ha : a ≤ m := (le_max_left a b).trans (le_max_right _ _)
  have hb : b ≤ m := (le_max_right a b).trans (le_max_right _ _)
  calc
    _ ≤ x*m + y*m := add_le_add (mul_le_mul_of_nonneg_left ha hx)
      (mul_le_mul_of_nonneg_left hb hy)
    _ = (x+y)*m := (add_mul ..).symm
    _ ≤ 1*m := mul_le_mul_of_nonneg_right hs hm
    _ = _ := one_mul _

theorem mustSell_item_bound {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1) :
    x*a + y*b ≤ max a b := by
  calc
    _ ≤ x * max a b + y * max a b := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left a b) hx)
      (mul_le_mul_of_nonneg_left (le_max_right a b) hy)
    _ = _ := by rw [← add_mul, hs, one_mul]

theorem sold_bundle_attains {s c : ℝ} (h : -c ≤ s) : itemCeiling (s+c) (s+c) = s+c := by
  simp [itemCeiling, show 0 ≤ s+c by linarith]

theorem no_sale_attains : itemCeiling 0 0 = 0 := by simp [itemCeiling]

theorem winner_attains {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ a) : itemCeiling a b = a := by
  simp [itemCeiling, ha, hb]

noncomputable section
structure BidderWeights where
  first : Profile → Allocation
  second : Profile → Allocation

def BidderWeights.score (w : BidderWeights) (M : Mechanism) (p : Profile) : ℝ :=
  (M.q₁ p).1 * (w.first p).1 + (M.q₂ p).1 * (w.second p).1 +
    ((M.q₁ p).2 * (w.first p).2 + (M.q₂ p).2 * (w.second p).2)

def BidderWeights.ceiling (w : BidderWeights) (p : Profile) : ℝ :=
  itemCeiling (w.first p).1 (w.second p).1 + itemCeiling (w.first p).2 (w.second p).2

theorem BidderWeights.score_le (w : BidderWeights) {M : Mechanism} (hf : M.Feasible)
    (p : Profile) : w.score M p ≤ w.ceiling p := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂,hs₁,hs₂⟩ := hf p
  exact add_le_add (item_bound hx₁ hy₁ hs₁) (item_bound hx₂ hy₂ hs₂)

/-- Final integration step of §6. The first hypothesis is the integrated slice estimate;
the second concerns only the candidate, the field, and its two itemwise ceilings. -/
theorem revenue_le_of_slice_bound (w : BidderWeights) {M star : Mechanism} (hf : M.Feasible)
    (hSlices : M.revenue - star.revenue ≤ ∫ p, w.score M p - w.score star p)
    (hStar : ∀ᵐ p ∂(volume : Measure Profile), w.score star p = w.ceiling p) :
    M.revenue ≤ star.revenue := by
  apply sub_nonpos.mp
  apply hSlices.trans
  apply integral_nonpos_of_ae
  filter_upwards [hStar] with p hp
  exact sub_nonpos.mpr (hp ▸ w.score_le hf p)
end
end ShiftedAuction
