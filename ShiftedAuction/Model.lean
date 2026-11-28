import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod

/-! Two additive bidders with independent uniform coordinates. -/

open MeasureTheory

namespace ShiftedAuction

abbrev Coordinate := ↥unitInterval
abbrev Bid := Coordinate × Coordinate
abbrev Profile := Bid × Bid
abbrev Allocation := ℝ × ℝ

/-- The product volume on the profile is the law of four independent uniform coordinates. -/
example : IsProbabilityMeasure (volume : Measure Profile) := inferInstance

def valuation (c : ℝ) (y : Bid) (a : Allocation) : ℝ :=
  (c + (y.1 : ℝ)) * a.1 + (c + (y.2 : ℝ)) * a.2

/-- Allocations and payments are conditional expectations over the mechanism's randomness. -/
structure Mechanism where
  q₁ : Profile → Allocation
  q₂ : Profile → Allocation
  t₁ : Profile → ℝ
  t₂ : Profile → ℝ

namespace Mechanism

def utility₁ (M : Mechanism) (c : ℝ) (trueBid : Bid) (reports : Profile) : ℝ :=
  valuation c trueBid (M.q₁ reports) - M.t₁ reports

def utility₂ (M : Mechanism) (c : ℝ) (trueBid : Bid) (reports : Profile) : ℝ :=
  valuation c trueBid (M.q₂ reports) - M.t₂ reports

def DSIC (M : Mechanism) (c : ℝ) : Prop :=
  (∀ y y' z : Bid, M.utility₁ c y (y', z) ≤ M.utility₁ c y (y, z)) ∧
  (∀ y z z' : Bid, M.utility₂ c z (y, z') ≤ M.utility₂ c z (y, z))

def ExPostIR (M : Mechanism) (c : ℝ) : Prop :=
  ∀ p : Profile, 0 ≤ M.utility₁ c p.1 p ∧ 0 ≤ M.utility₂ c p.2 p

/-- Bounds are pointwise. Nonnegativity and supply at most one imply every probability is ≤ 1. -/
def Feasible (M : Mechanism) : Prop :=
  ∀ p : Profile,
    0 ≤ (M.q₁ p).1 ∧ 0 ≤ (M.q₁ p).2 ∧ 0 ≤ (M.q₂ p).1 ∧ 0 ≤ (M.q₂ p).2 ∧
    (M.q₁ p).1 + (M.q₂ p).1 ≤ 1 ∧ (M.q₁ p).2 + (M.q₂ p).2 ≤ 1

def MustSell (M : Mechanism) : Prop :=
  ∀ᵐ p : Profile ∂volume,
    (M.q₁ p).1 + (M.q₂ p).1 = 1 ∧ (M.q₁ p).2 + (M.q₂ p).2 = 1

def Regular (M : Mechanism) : Prop :=
  Measurable M.q₁ ∧ Measurable M.q₂ ∧ Measurable M.t₁ ∧ Measurable M.t₂ ∧
  Integrable M.t₁ volume ∧ Integrable M.t₂ volume

def Admissible (M : Mechanism) (c : ℝ) : Prop :=
  M.Regular ∧ M.Feasible ∧ M.DSIC c ∧ M.ExPostIR c

noncomputable def revenue (M : Mechanism) : ℝ :=
  ∫ p : Profile, M.t₁ p + M.t₂ p

end Mechanism
end ShiftedAuction
