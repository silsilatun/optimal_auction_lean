import ShiftedAuction.Mechanism
import ShiftedAuction.Dominance

/-! The field used by the two bidders on each sale outcome (§§3,6). -/
noncomputable section
open MeasureTheory
namespace ShiftedAuction
open Sale Menu

private theorem sold_score_of_winner {r : Option ℝ} {p : Profile} {a : Sale}
    (h : winner r p = some a) : soldScore a p = soldMax p := by
  have hw : soldWinner p = a := by
    cases r with
    | none => simpa [winner] using h
    | some e =>
      by_cases he : soldMax p ≤ e
      · simp [winner,he] at h
      · simpa [winner,he] using h
  rw [← hw, soldWinner_score]

private def itemWeights (c : ℝ) (y : Bid) (q : Allocation) : Allocation :=
  (3*(y.1:ℝ)/2-q.1/2+c, 3*(y.2:ℝ)/2-q.2/2+c)

private def bothWeights (c : ℝ) (S : Allocation) : Allocation × Allocation :=
  ((S.1+c,S.2+c),(S.1+c,S.2+c))

def outcomeWeights (c : ℝ) (S : Bid → Bid → Allocation) (p : Profile) :
    Option Sale → Allocation × Allocation
  | none => ((0,0),(0,0))
  | some bundle₁ => bothWeights c (S p.1 p.2)
  | some bundle₂ => bothWeights c (S p.2 p.1)
  | some split₁₂ => (itemWeights c p.1 (1,0), itemWeights c p.2 (0,1))
  | some split₂₁ => (itemWeights c p.1 (0,1), itemWeights c p.2 (1,0))

def saleWeights (c : ℝ) (r : Option ℝ) (S : Bid → Bid → Allocation) : BidderWeights where
  first p := (outcomeWeights c S p (winner r p)).1
  second p := (outcomeWeights c S p (winner r p)).2

/-- Only sold bundle pairs need the component floor. -/
def BundleFloor (c : ℝ) (r : Option ℝ) (S : Bid → Bid → Allocation) (p : Profile) : Prop :=
  (winner r p = some bundle₁ → -c ≤ (S p.1 p.2).1 ∧ -c ≤ (S p.1 p.2).2) ∧
  (winner r p = some bundle₂ → -c ≤ (S p.2 p.1).1 ∧ -c ≤ (S p.2 p.1).2)

theorem candidate_attains_ceiling {c : ℝ} (hc : 0 ≤ c) (r : Option ℝ)
    (S : Bid → Bid → Allocation) (p : Profile) (hfloor : BundleFloor c r S p) :
    (saleWeights c r S).score (candidate c r) p = (saleWeights c r S).ceiling p := by
  have hx := p.1.1.property.1
  have hy := p.1.2.property.1
  have hz := p.2.1.property.1
  have ht := p.2.2.property.1
  have ha := soldScore_le p bundle₁
  have hb := soldScore_le p bundle₂
  cases hw : winner r p with
  | none => simp [BidderWeights.score, BidderWeights.ceiling, saleWeights, candidate, hw,
      alloc₁, alloc₂, outcomeWeights, itemCeiling]
  | some a =>
    have he := sold_score_of_winner hw
    rw [← he] at ha hb
    cases a with
    | bundle₁ =>
      obtain ⟨h₁,h₂⟩ := hfloor.1 hw
      simp [BidderWeights.score, BidderWeights.ceiling, saleWeights, candidate, hw, alloc₁,
        alloc₂, outcomeWeights, bothWeights, sold_bundle_attains h₁, sold_bundle_attains h₂]
    | bundle₂ =>
      obtain ⟨h₁,h₂⟩ := hfloor.2 hw
      simp [BidderWeights.score, BidderWeights.ceiling, saleWeights, candidate, hw, alloc₁,
        alloc₂, outcomeWeights, bothWeights, sold_bundle_attains h₁, sold_bundle_attains h₂]
    | split₁₂ =>
      simp only [soldScore, total] at ha hb
      simp [BidderWeights.score, BidderWeights.ceiling, saleWeights, candidate, hw, alloc₁,
        alloc₂, outcomeWeights, itemWeights, itemCeiling, max_def] <;> split_ifs <;> linarith
    | split₂₁ =>
      simp only [soldScore, total] at ha hb
      simp [BidderWeights.score, BidderWeights.ceiling, saleWeights, candidate, hw, alloc₁,
        alloc₂, outcomeWeights, itemWeights, itemCeiling, max_def] <;> split_ifs <;> linarith

end ShiftedAuction
