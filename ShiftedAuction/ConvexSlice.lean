import ShiftedAuction.Model
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A truthful bidder's utility extends as a supremum of supporting affine functions. -/

namespace ShiftedAuction
noncomputable section
open MeasureTheory

def bidPoint (y : Bid) : ℝ × ℝ := (y.1, y.2)

/-- An arbitrary direct menu after fixing the other bidder's report. -/
structure BidderMenu where
  alloc : Bid → Allocation
  price : Bid → ℝ

namespace BidderMenu

def payoff (m : BidderMenu) (c : ℝ) (x : ℝ × ℝ) (r : Bid) : ℝ :=
  (c + x.1) * (m.alloc r).1 + (c + x.2) * (m.alloc r).2 - m.price r

def Truthful (m : BidderMenu) (c : ℝ) : Prop :=
  ∀ y r, m.payoff c (bidPoint y) r ≤ m.payoff c (bidPoint y) y

def BoundedAlloc (m : BidderMenu) : Prop :=
  ∀ r, (m.alloc r).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (m.alloc r).2 ∈ Set.Icc (0 : ℝ) 1

def extendedUtility (m : BidderMenu) (c : ℝ) (x : ℝ × ℝ) : ℝ := ⨆ r, m.payoff c x r

private theorem coord_increment (d a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    d*a ≤ |d| := by
  calc d*a ≤ |d*a| := le_abs_self _
       _ = |d| * a := by rw [abs_mul, abs_of_nonneg ha.1]
       _ ≤ |d| := by simpa using mul_le_mul_of_nonneg_left ha.2 (abs_nonneg d)

private theorem payoff_increment (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc)
    (x y : ℝ × ℝ) (r : Bid) :
    m.payoff c x r ≤ m.payoff c y r + (|x.1-y.1| + |x.2-y.2|) := by
  unfold payoff
  nlinarith [coord_increment (x.1-y.1) _ (hm r).1, coord_increment (x.2-y.2) _ (hm r).2]

/-- Truth at one reference type and bounded allocation slopes bound every report's payoff. -/
theorem payoff_bddAbove (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc) (ht : m.Truthful c)
    (x : ℝ × ℝ) : BddAbove (Set.range (m.payoff c x)) := by
  let y : Bid := (0,0)
  refine ⟨m.payoff c (bidPoint y) y + (|x.1-(bidPoint y).1| + |x.2-(bidPoint y).2|), ?_⟩
  rintro _ ⟨r,rfl⟩
  exact (m.payoff_increment c hm x _ r).trans (add_le_add_left (ht y r) _)

theorem payoff_le (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc) (ht : m.Truthful c)
    (x : ℝ × ℝ) (r : Bid) : m.payoff c x r ≤ m.extendedUtility c x :=
  le_ciSup (m.payoff_bddAbove c hm ht x) r

theorem extendedUtility_at_bid (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc)
    (ht : m.Truthful c) (y : Bid) :
    m.extendedUtility c (bidPoint y) = m.payoff c (bidPoint y) y :=
  le_antisymm (ciSup_le (ht y)) (m.payoff_le c hm ht _ y)

/-- The allocation at the reported type is a subgradient, including on the boundary of the square. -/
theorem allocation_supports (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc)
    (ht : m.Truthful c) (y : Bid) (x : ℝ × ℝ) :
    m.extendedUtility c (bidPoint y) +
      ((x.1-(y.1:ℝ))*(m.alloc y).1 + (x.2-(y.2:ℝ))*(m.alloc y).2) ≤
      m.extendedUtility c x := by
  rw [m.extendedUtility_at_bid c hm ht]
  calc _ = m.payoff c x y := by unfold payoff bidPoint; dsimp; ring
       _ ≤ _ := m.payoff_le c hm ht _ _

theorem extendedUtility_convex (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc)
    (ht : m.Truthful c) : ConvexOn ℝ Set.univ (m.extendedUtility c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  apply ciSup_le
  intro r
  calc
    m.payoff c (a • x + b • y) r = a * m.payoff c x r + b * m.payoff c y r := by
      have ha' : a = 1-b := by linarith
      rw [ha']
      unfold payoff
      change (c + ((1-b)*x.1+b*y.1)) * _ + (c + ((1-b)*x.2+b*y.2)) * _ - _ = _
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (m.payoff_le c hm ht x r) ha)
      (mul_le_mul_of_nonneg_left (m.payoff_le c hm ht y r) hb)

theorem extendedUtility_mono (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc)
    (ht : m.Truthful c) : Monotone (m.extendedUtility c) := by
  intro x y hxy
  apply ciSup_le
  intro r
  apply le_trans _ (m.payoff_le c hm ht y r)
  unfold payoff
  exact sub_le_sub_right (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add_right hxy.1 _) (hm r).1.1)
    (mul_le_mul_of_nonneg_right (add_le_add_right hxy.2 _) (hm r).2.1)) _

/-- Unit Lipschitz constant for the ℓ¹ distance used in the manuscript. -/
theorem extendedUtility_lipschitz_l1 (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc)
    (ht : m.Truthful c) (x y : ℝ × ℝ) :
    |m.extendedUtility c x - m.extendedUtility c y| ≤ |x.1-y.1| + |x.2-y.2| := by
  have upper (v w : ℝ × ℝ) :
      m.extendedUtility c v ≤ m.extendedUtility c w + (|v.1-w.1| + |v.2-w.2|) :=
    ciSup_le fun r => (m.payoff_increment c hm v w r).trans (add_le_add_left (m.payoff_le c hm ht w r) _)
  have h := upper y x
  rw [abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2] at h
  exact abs_le.mpr ⟨by linarith, by linarith [upper x y]⟩

/-- The derivative of the supporting affine function is the allocation vector. -/
def linearAllocation (m : BidderMenu) (r : Bid) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (m.alloc r).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (m.alloc r).2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem payoff_hasFDerivAt (m : BidderMenu) (c : ℝ) (x : ℝ × ℝ) (r : Bid) :
    HasFDerivAt (fun w => m.payoff c w r) (m.linearAllocation r) x := by
  unfold payoff linearAllocation
  fun_prop

theorem extendedUtility_hasFDerivAt (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc)
    (ht : m.Truthful c) (y : Bid) (hy : DifferentiableAt ℝ (m.extendedUtility c) (bidPoint y)) :
    HasFDerivAt (m.extendedUtility c) (m.linearAllocation y) (bidPoint y) := by
  have hmin : IsLocalMin (fun x => m.extendedUtility c x - m.payoff c x y) (bidPoint y) := by
    apply Filter.Eventually.of_forall
    intro x
    change m.extendedUtility c (bidPoint y) - m.payoff c (bidPoint y) y ≤ _
    rw [m.extendedUtility_at_bid c hm ht, sub_self]
    exact sub_nonneg.mpr (m.payoff_le c hm ht x y)
  have hzero := hmin.hasFDerivAt_eq_zero
    (hy.hasFDerivAt.sub (m.payoff_hasFDerivAt c (bidPoint y) y))
  exact (sub_eq_zero.mp hzero) ▸ hy.hasFDerivAt

/-- Lebesgue-almost every report under the original bid law has allocation as its derivative. -/
theorem ae_extendedUtility_hasFDerivAt (m : BidderMenu) (c : ℝ) (hm : m.BoundedAlloc)
    (ht : m.Truthful c) :
    ∀ᵐ y : Bid ∂MeasureTheory.volume,
      HasFDerivAt (m.extendedUtility c) (m.linearAllocation y) (bidPoint y) := by
  have hLip : LipschitzWith 2 (m.extendedUtility c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num only [NNReal.coe_ofNat]
    linarith [m.extendedUtility_lipschitz_l1 c hm ht x y,
      le_max_left |x.1-y.1| |x.2-y.2|, le_max_right |x.1-y.1| |x.2-y.2|]
  have hfull := hLip.ae_differentiableAt (μ := (volume : Measure ℝ).prod volume)
  let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict unitInterval
  have hμ : μ.prod μ ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    MeasureTheory.Measure.prod_mono MeasureTheory.Measure.restrict_le_self MeasureTheory.Measure.restrict_le_self
  have hsmall := hfull.filter_mono (MeasureTheory.ae_mono hμ)
  have hp := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have hd : ∀ᵐ y : Bid ∂MeasureTheory.volume, DifferentiableAt ℝ (m.extendedUtility c) (bidPoint y) :=
    hp.quasiMeasurePreserving.tendsto_ae.eventually hsmall
  exact hd.mono fun y hy => m.extendedUtility_hasFDerivAt c hm ht y hy

end BidderMenu

namespace Mechanism

def firstMenu (M : Mechanism) (z : Bid) : BidderMenu :=
  ⟨fun y => M.q₁ (y,z), fun y => M.t₁ (y,z)⟩

def secondMenu (M : Mechanism) (y : Bid) : BidderMenu :=
  ⟨fun z => M.q₂ (y,z), fun z => M.t₂ (y,z)⟩

theorem firstMenu_truthful (M : Mechanism) (c : ℝ) (h : M.DSIC c) (z : Bid) :
    (M.firstMenu z).Truthful c := fun y r => h.1 y r z

theorem secondMenu_truthful (M : Mechanism) (c : ℝ) (h : M.DSIC c) (y : Bid) :
    (M.secondMenu y).Truthful c := fun z r => h.2 y z r

theorem firstMenu_bounded (M : Mechanism) (h : M.Feasible) (z : Bid) :
    (M.firstMenu z).BoundedAlloc := by
  intro y
  rcases h (y,z) with ⟨ha,hb,hc,hd,he,hf⟩
  exact ⟨⟨ha, by dsimp [firstMenu]; linarith⟩, ⟨hb, by dsimp [firstMenu]; linarith⟩⟩

theorem secondMenu_bounded (M : Mechanism) (h : M.Feasible) (y : Bid) :
    (M.secondMenu y).BoundedAlloc := by
  intro z
  rcases h (y,z) with ⟨ha,hb,hc,hd,he,hf⟩
  exact ⟨⟨hc, by dsimp [secondMenu]; linarith⟩, ⟨hd, by dsimp [secondMenu]; linarith⟩⟩

end Mechanism
end
end ShiftedAuction
