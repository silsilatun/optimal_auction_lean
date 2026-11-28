import ShiftedAuction.ConvexSlice
import ShiftedAuction.SquareRevenue

noncomputable section
open MeasureTheory
namespace ShiftedAuction

def squareFunctional (φ : ℝ × ℝ → ℝ) : ℝ :=
  φ (0,0) + (∫ b : Coordinate, φ (1,b)) + (∫ a : Coordinate, φ (a,1))
    - 3 * ∫ y : Bid, φ (bidPoint y)

def dot (a v : Allocation) := a.1*v.1 + a.2*v.2

/-- The analytic integration-by-parts identity includes the signed losing measure
as a functional on actual continuous representatives. -/
def HasSliceLaw (V : Bid → Allocation) (loser : (ℝ × ℝ → ℝ) → ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, LipschitzWith 2 φ →
    squareFunctional φ = (∫ y : Bid, (fderiv ℝ φ (bidPoint y)) (V y)) + loser φ

def LoserNonpos (loser : (ℝ × ℝ → ℝ) → ℝ) :=
  ∀ φ : ℝ × ℝ → ℝ, Continuous φ → ConvexOn ℝ Set.univ φ → Monotone φ → loser φ ≤ 0

namespace BidderSlice

def menu (s : BidderSlice) : BidderMenu := ⟨s.alloc,s.pay⟩
def ext (s : BidderSlice) (c : ℝ) := s.menu.extendedUtility c

theorem bounded_menu (s : BidderSlice) : s.menu.BoundedAlloc :=
  fun y => ⟨s.range₁ y,s.range₂ y⟩

theorem ext_at_report (s : BidderSlice) {c : ℝ} (hi : s.IC c) (y : Bid) :
    s.ext c (bidPoint y) = s.utility c y :=
  s.menu.extendedUtility_at_bid c s.bounded_menu hi y

theorem ext_lipschitz (s : BidderSlice) {c : ℝ} (hi : s.IC c) : LipschitzWith 2 (s.ext c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  norm_num only [NNReal.coe_ofNat]
  have h := s.menu.extendedUtility_lipschitz_l1 c s.bounded_menu hi x y
  change |s.ext c x - s.ext c y| ≤ _ at h
  linarith [le_max_left |x.1-y.1| |x.2-y.2|, le_max_right |x.1-y.1| |x.2-y.2|]

theorem squareFunctional_ext (s : BidderSlice) {c : ℝ} (hi : s.IC c) :
    squareFunctional (s.ext c) = s.utility c (0,0) + s.boundaryRevenue c := by
  have h₀ := s.ext_at_report hi (0,0)
  have htop (a : Coordinate) := s.ext_at_report hi (a,1)
  have hright (b : Coordinate) := s.ext_at_report hi (1,b)
  change s.ext c (0,0) = _ at h₀
  change ∀ a : Coordinate, s.ext c ((a:ℝ),1) = _ at htop
  change ∀ b : Coordinate, s.ext c (1,(b:ℝ)) = _ at hright
  simp only [squareFunctional, boundaryRevenue, h₀, htop, hright, s.ext_at_report hi]
  ring

theorem boundary_eq_field (s : BidderSlice) {c : ℝ} (hi : s.IC c) {V L}
    (hlaw : HasSliceLaw V L) :
    s.boundaryRevenue c = (∫ y : Bid, dot (s.alloc y) (V y)) + L (s.ext c) - s.utility c (0,0) := by
  have H := hlaw (s.ext c) (s.ext_lipschitz hi)
  rw [s.squareFunctional_ext hi] at H
  have hgrad : (∫ y : Bid, (fderiv ℝ (s.ext c) (bidPoint y)) (V y)) =
      ∫ y : Bid, dot (s.alloc y) (V y) := by
    apply integral_congr_ae
    filter_upwards [s.menu.ae_extendedUtility_hasFDerivAt c s.bounded_menu hi] with y hy
    change fderiv ℝ (s.menu.extendedUtility c) (bidPoint y) (V y) = _
    rw [hy.fderiv]
    rfl
  rw [hgrad] at H
  linarith

theorem boundary_le_field (s : BidderSlice) {c : ℝ} (hi : s.IC c) (hir : 0 ≤ s.utility c (0,0))
    {V L} (hlaw : HasSliceLaw V L) (hL : LoserNonpos L) :
    s.boundaryRevenue c ≤ ∫ y : Bid, dot (s.alloc y) (V y) := by
  rw [s.boundary_eq_field hi hlaw]
  have h := hL (s.ext c) (s.ext_lipschitz hi).continuous
    (s.menu.extendedUtility_convex c s.bounded_menu hi) (s.menu.extendedUtility_mono c s.bounded_menu hi)
  linarith

end BidderSlice
end ShiftedAuction
