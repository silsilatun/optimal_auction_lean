import ShiftedAuction.Envelope
import ShiftedAuction.Model
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith

/-! Both bidders admit the same coordinate-envelope argument even for asymmetric mechanisms. -/
noncomputable section
open MeasureTheory Set
namespace ShiftedAuction

def clip (x : ℝ) : Coordinate := Set.projIcc 0 1 zero_le_one x

@[simp] theorem coe_clip_of_mem {x : ℝ} (hx : x ∈ Icc 0 1) : (clip x : ℝ) = x := by
  simp [clip, Set.projIcc_of_mem _ hx]

structure BidderSlice where
  alloc : Bid → Allocation
  pay : Bid → ℝ
  range₁ : ∀ y, (alloc y).1 ∈ Icc 0 1
  range₂ : ∀ y, (alloc y).2 ∈ Icc 0 1

namespace BidderSlice

def utility (s : BidderSlice) (c : ℝ) (y : Bid) :=
  valuation c y (s.alloc y) - s.pay y

def IC (s : BidderSlice) (c : ℝ) := ∀ y r : Bid,
  valuation c y (s.alloc r) - s.pay r ≤ s.utility c y

def first (s : BidderSlice) (b : Coordinate) : CoordinateMenu Coordinate where
  varied r := (s.alloc (r,b)).1
  fixedGood r := (s.alloc (r,b)).2
  payment r := s.pay (r,b)
  varied_range r := s.range₁ (r,b)
  report := clip

def second (s : BidderSlice) (a : Coordinate) : CoordinateMenu Coordinate where
  varied r := (s.alloc (a,r)).2
  fixedGood r := (s.alloc (a,r)).1
  payment r := s.pay (a,r)
  varied_range r := s.range₂ (a,r)
  report := clip

theorem first_truthful {s : BidderSlice} {c : ℝ} (h : s.IC c) (b : Coordinate) :
    (s.first b).Truthful c b := by
  intro x hx r _
  have H := h (clip x,b) (clip r,b)
  simpa only [utility, valuation, coe_clip_of_mem hx, CoordinateMenu.payoff, first] using H

theorem second_truthful {s : BidderSlice} {c : ℝ} (h : s.IC c) (a : Coordinate) :
    (s.second a).Truthful c a := by
  intro x hx r _
  have H := h (a,clip x) (a,clip r)
  simpa only [utility, valuation, coe_clip_of_mem hx, CoordinateMenu.payoff, second,
    add_comm] using H

end BidderSlice

namespace Mechanism

def slice₁ (M : Mechanism) (hf : M.Feasible) (z : Bid) : BidderSlice where
  alloc y := M.q₁ (y,z)
  pay y := M.t₁ (y,z)
  range₁ y := by obtain ⟨ha, _, hb, _, hab, _⟩ := hf (y,z); exact ⟨ha, by linarith⟩
  range₂ y := by obtain ⟨_, ha, _, hb, _, hab⟩ := hf (y,z); exact ⟨ha, by linarith⟩

def slice₂ (M : Mechanism) (hf : M.Feasible) (y : Bid) : BidderSlice where
  alloc z := M.q₂ (y,z)
  pay z := M.t₂ (y,z)
  range₁ z := by obtain ⟨ha, _, hb, _, hab, _⟩ := hf (y,z); exact ⟨hb, by linarith⟩
  range₂ z := by obtain ⟨_, ha, _, hb, _, hab⟩ := hf (y,z); exact ⟨hb, by linarith⟩

theorem slice₁_ic {M : Mechanism} (hf : M.Feasible) {c : ℝ} (hd : M.DSIC c) (z : Bid) :
    (M.slice₁ hf z).IC c := fun y r => hd.1 y r z

theorem slice₂_ic {M : Mechanism} (hf : M.Feasible) {c : ℝ} (hd : M.DSIC c) (y : Bid) :
    (M.slice₂ hf y).IC c := fun z r => hd.2 y z r

end Mechanism
end ShiftedAuction
