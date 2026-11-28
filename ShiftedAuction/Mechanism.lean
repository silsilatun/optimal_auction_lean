import ShiftedAuction.Model
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Four sale outcomes and an optional reserve. Both bidders share one tie-breaking rule. -/

open MeasureTheory

namespace ShiftedAuction
noncomputable section

inductive Sale where
  | bundle₁ | bundle₂ | split₁₂ | split₂₁
  deriving DecidableEq

namespace Menu
open Sale

def total (y : Bid) : ℝ := (y.1 : ℝ) + y.2

/-- Reported welfare plus outcome boost, with the common term 2c removed. -/
def soldScore : Sale → Profile → ℝ
  | bundle₁, p => total p.1
  | bundle₂, p => total p.2
  | split₁₂, p => (p.1.1 : ℝ) + p.2.2 - 1 / 3
  | split₂₁, p => (p.1.2 : ℝ) + p.2.1 - 1 / 3

def bundleMax (p : Profile) := max (soldScore bundle₁ p) (soldScore bundle₂ p)
def splitMax (p : Profile) := max (soldScore split₁₂ p) (soldScore split₂₁ p)
def soldMax (p : Profile) := max (bundleMax p) (splitMax p)

def soldWinner (p : Profile) : Sale :=
  if splitMax p ≤ bundleMax p then
    if soldScore bundle₂ p ≤ soldScore bundle₁ p then bundle₁ else bundle₂
  else
    if soldScore split₂₁ p ≤ soldScore split₁₂ p then split₁₂ else split₂₁

def winner (r : Option ℝ) (p : Profile) : Option Sale :=
  match r with
  | none => some (soldWinner p)
  | some e => if soldMax p ≤ e then none else some (soldWinner p)

def score (r : Option ℝ) (p : Profile) : Option Sale → ℝ
  | none => r.getD 0
  | some a => soldScore a p

def best (r : Option ℝ) (p : Profile) : ℝ :=
  match r with
  | none => soldMax p
  | some e => max (soldMax p) e

def outside (r : Option ℝ) (z : Bid) : ℝ :=
  match r with
  | none => total z
  | some e => max (total z) e

theorem soldScore_le (p : Profile) (a : Sale) : soldScore a p ≤ soldMax p := by
  cases a with
  | bundle₁ => exact (le_max_left _ _).trans (le_max_left _ _)
  | bundle₂ => exact (le_max_right _ _).trans (le_max_left _ _)
  | split₁₂ => exact (le_max_left _ _).trans (le_max_right _ _)
  | split₂₁ => exact (le_max_right _ _).trans (le_max_right _ _)

theorem soldWinner_score (p : Profile) : soldScore (soldWinner p) p = soldMax p := by
  unfold soldWinner soldMax
  split
  next h =>
    rw [max_eq_left h]
    unfold bundleMax
    split
    next h' => exact (max_eq_left h').symm
    next h' => exact (max_eq_right (le_of_not_ge h')).symm
  next h =>
    rw [max_eq_right (le_of_not_ge h)]
    unfold splitMax
    split
    next h' => exact (max_eq_left h').symm
    next h' => exact (max_eq_right (le_of_not_ge h')).symm

theorem score_winner (r : Option ℝ) (p : Profile) : score r p (winner r p) = best r p := by
  cases r with
  | none => exact soldWinner_score p
  | some e =>
    by_cases h : soldMax p ≤ e
    · simp [winner, best, h, score]
    · simp [winner, best, h, score, soldWinner_score, max_eq_left (le_of_not_ge h)]

/-- Even an outcome selected by a misreport is among the alternatives available at the truth. -/
theorem deviation_score_le (r : Option ℝ) (p p' : Profile) :
    score r p (winner r p') ≤ best r p := by
  cases r with
  | none => exact soldScore_le p (soldWinner p')
  | some e =>
    by_cases h : soldMax p' ≤ e
    · simp [winner, h, best, score]
    · simpa [winner, h, best, score] using
        (soldScore_le p (soldWinner p')).trans (le_max_left (soldMax p) e)

theorem outside_le_best (r : Option ℝ) (p : Profile) :
    outside r p.1 ≤ best r p ∧ outside r p.2 ≤ best r p := by
  have h₁ := soldScore_le p bundle₁
  have h₂ := soldScore_le p bundle₂
  cases r with
  | none => exact ⟨h₁, h₂⟩
  | some e =>
    exact ⟨max_le_max_right _ h₁, max_le_max_right _ h₂⟩

def alloc₁ : Option Sale → Allocation
  | some bundle₁ => (1, 1)
  | some split₁₂ => (1, 0)
  | some split₂₁ => (0, 1)
  | _ => (0, 0)

def alloc₂ : Option Sale → Allocation
  | some bundle₂ => (1, 1)
  | some split₁₂ => (0, 1)
  | some split₂₁ => (1, 0)
  | _ => (0, 0)

/-- Prices at fixed opponent type. The unsold alternative has price zero whenever selected. -/
def price₁ (c : ℝ) (r : Option ℝ) (z : Bid) : Option Sale → ℝ
  | none => outside r z - r.getD 0
  | some bundle₁ => 2*c + outside r z
  | some bundle₂ => outside r z - total z
  | some split₁₂ => c + outside r z - z.2 + 1/3
  | some split₂₁ => c + outside r z - z.1 + 1/3

def price₂ (c : ℝ) (r : Option ℝ) (y : Bid) : Option Sale → ℝ
  | none => outside r y - r.getD 0
  | some bundle₁ => outside r y - total y
  | some bundle₂ => 2*c + outside r y
  | some split₁₂ => c + outside r y - y.1 + 1/3
  | some split₂₁ => c + outside r y - y.2 + 1/3

theorem payoff₁ (c : ℝ) (r : Option ℝ) (y z : Bid) (o : Option Sale) :
    valuation c y (alloc₁ o) - price₁ c r z o = score r (y,z) o - outside r z := by
  cases o with
  | none => simp [valuation, alloc₁, price₁, score]
  | some a => cases a <;> simp [valuation, alloc₁, price₁, score, soldScore, total] <;> ring

theorem payoff₂ (c : ℝ) (r : Option ℝ) (y z : Bid) (o : Option Sale) :
    valuation c z (alloc₂ o) - price₂ c r y o = score r (y,z) o - outside r y := by
  cases o with
  | none => simp [valuation, alloc₂, price₂, score]
  | some a => cases a <;> simp [valuation, alloc₂, price₂, score, soldScore, total] <;> ring

@[fun_prop] theorem continuous_soldScore (a : Sale) : Continuous (soldScore a) := by
  cases a <;> change Continuous (fun p : Profile => soldScore _ p) <;>
    simp only [soldScore, total] <;> fun_prop

@[fun_prop] theorem continuous_bundleMax : Continuous bundleMax := by unfold bundleMax; fun_prop
@[fun_prop] theorem continuous_splitMax : Continuous splitMax := by unfold splitMax; fun_prop
@[fun_prop] theorem continuous_soldMax : Continuous soldMax := by unfold soldMax; fun_prop

/-- A property stable under measurable case splits holds for the chosen branch if it holds
for each of the five alternatives. This supplies both measurability and integrability. -/
private theorem of_winner_branches {β : Type*} (P : (Profile → β) → Prop)
    (branch : ∀ {C : Profile → Prop} [DecidablePred C] {f g : Profile → β},
      MeasurableSet {p | C p} → P f → P g → P (fun p => if C p then f p else g p))
    (r : Option ℝ) (f : Option Sale → Profile → β) (hf : ∀ o, P (f o)) :
    P (fun p => f (winner r p) p) := by
  have hs : P (fun p => f (some (soldWinner p)) p) := by
    have eqn : (fun p => f (some (soldWinner p)) p) =
        (fun p => if splitMax p ≤ bundleMax p then
          if soldScore bundle₂ p ≤ soldScore bundle₁ p then f (some bundle₁) p
          else f (some bundle₂) p
        else if soldScore split₂₁ p ≤ soldScore split₁₂ p then f (some split₁₂) p
          else f (some split₂₁) p) := by
      funext p
      unfold soldWinner
      split <;> split <;> rfl
    rw [eqn]
    apply branch (measurableSet_le continuous_splitMax.measurable continuous_bundleMax.measurable)
    · exact branch (measurableSet_le (continuous_soldScore _).measurable
          (continuous_soldScore _).measurable) (hf _) (hf _)
    · exact branch (measurableSet_le (continuous_soldScore _).measurable
          (continuous_soldScore _).measurable) (hf _) (hf _)
  cases r with
  | none => exact hs
  | some e =>
    have eqn : (fun p => f (winner (some e) p) p) =
        (fun p => if soldMax p ≤ e then f none p else f (some (soldWinner p)) p) := by
      funext p
      by_cases h : soldMax p ≤ e <;> simp [winner, h]
    rw [eqn]
    exact branch (measurableSet_le continuous_soldMax.measurable measurable_const) (hf none) hs

theorem measurable_winner_branches {β : Type*} [MeasurableSpace β] (r : Option ℝ)
    (f : Option Sale → Profile → β) (hf : ∀ o, Measurable (f o)) :
    Measurable (fun p => f (winner r p) p) :=
  of_winner_branches Measurable (fun hs h₁ h₂ => Measurable.ite hs h₁ h₂) r f hf

theorem integrable_winner_branches (r : Option ℝ) (f : Option Sale → Profile → ℝ)
    (hf : ∀ o, Integrable (f o) volume) : Integrable (fun p => f (winner r p) p) volume := by
  apply of_winner_branches (fun g => Integrable g volume) _ r f hf
  intro C instC f g hs hf hg
  let _ : DecidablePred (fun x => x ∈ {p | C p}) := instC
  exact Integrable.piecewise (s := {p | C p}) hs.nullMeasurableSet hf.integrableOn hg.integrableOn

theorem continuous_price₁ (c : ℝ) (r : Option ℝ) (o : Option Sale) :
    Continuous (fun p : Profile => price₁ c r p.2 o) := by
  cases r <;> cases o with
  | none => simp only [price₁, outside, total]; fun_prop
  | some a => cases a <;> simp only [price₁, outside, total] <;> fun_prop

theorem continuous_price₂ (c : ℝ) (r : Option ℝ) (o : Option Sale) :
    Continuous (fun p : Profile => price₂ c r p.1 o) := by
  cases r <;> cases o with
  | none => simp only [price₂, outside, total]; fun_prop
  | some a => cases a <;> simp only [price₂, outside, total] <;> fun_prop

end Menu

open Menu

/-- The four-outcome mechanism with reserve absent, or the five-outcome mechanism at reserve e. -/
def candidate (c : ℝ) (r : Option ℝ) : Mechanism where
  q₁ p := alloc₁ (winner r p)
  q₂ p := alloc₂ (winner r p)
  t₁ p := price₁ c r p.2 (winner r p)
  t₂ p := price₂ c r p.1 (winner r p)

theorem candidate_dsic (c : ℝ) (r : Option ℝ) : (candidate c r).DSIC c := by
  constructor
  · intro y y' z
    dsimp only [Mechanism.utility₁, candidate]
    rw [payoff₁, payoff₁, score_winner]
    exact sub_le_sub_right (deviation_score_le r (y,z) (y',z)) _
  · intro y z z'
    dsimp only [Mechanism.utility₂, candidate]
    rw [payoff₂, payoff₂, score_winner]
    exact sub_le_sub_right (deviation_score_le r (y,z) (y,z')) _

theorem candidate_ir (c : ℝ) (r : Option ℝ) : (candidate c r).ExPostIR c := by
  rintro ⟨y,z⟩
  dsimp only [Mechanism.utility₁, Mechanism.utility₂, candidate]
  rw [payoff₁, payoff₂, score_winner]
  exact ⟨sub_nonneg.mpr (outside_le_best r (y,z)).2, sub_nonneg.mpr (outside_le_best r (y,z)).1⟩

theorem candidate_utility₁ (c : ℝ) (r : Option ℝ) (p : Profile) :
    (candidate c r).utility₁ c p.1 p = best r p - outside r p.2 := by
  rcases p with ⟨y,z⟩
  exact (payoff₁ c r y z (winner r (y,z))).trans
    (congrArg (fun x => x - outside r z) (score_winner r (y,z)))

theorem candidate_utility₂ (c : ℝ) (r : Option ℝ) (p : Profile) :
    (candidate c r).utility₂ c p.2 p = best r p - outside r p.1 := by
  rcases p with ⟨y,z⟩
  exact (payoff₂ c r y z (winner r (y,z))).trans
    (congrArg (fun x => x - outside r y) (score_winner r (y,z)))

/-- The no-sale outcome has priority even on the boundary of the reserve triangles. -/
theorem winner_none_iff (e : ℝ) (he : e ≤ 1/3) (p : Profile) :
    winner (some e) p = none ↔ total p.1 ≤ e ∧ total p.2 ≤ e := by
  have h : winner (some e) p = none ↔ soldMax p ≤ e := by
    unfold winner
    split <;> simp_all
  rw [h]
  constructor
  · intro hmax
    exact ⟨(soldScore_le p .bundle₁).trans hmax, (soldScore_le p .bundle₂).trans hmax⟩
  · rintro ⟨hy,hz⟩
    unfold total at hy hz
    unfold soldMax bundleMax splitMax
    apply max_le (max_le hy hz)
    apply max_le <;> simp only [soldScore] <;>
      linarith [p.1.1.property.1, p.1.2.property.1, p.2.1.property.1, p.2.2.property.1]

theorem candidate_utility₁_low (c e : ℝ) (he : e ≤ 1/3) (p : Profile) (hz : total p.2 ≤ e) :
    (candidate c (some e)).utility₁ c p.1 p = max 0 (total p.1 - e) := by
  have h₁ : soldScore .split₁₂ p ≤ total p.1 := by
    unfold soldScore total
    unfold total at hz
    linarith [p.1.2.property.1, p.2.1.property.1]
  have h₂ : soldScore .split₂₁ p ≤ total p.1 := by
    unfold soldScore total
    unfold total at hz
    linarith [p.1.1.property.1, p.2.2.property.1]
  have hm : best (some e) p = max (total p.1) e := by
    apply le_antisymm
    · apply max_le _ (le_max_right _ _)
      apply max_le
      · exact max_le (le_max_left _ _) (hz.trans (le_max_right _ _))
      · exact (max_le h₁ h₂).trans (le_max_left _ _)
    · exact max_le ((soldScore_le p .bundle₁).trans (le_max_left _ _)) (le_max_right _ _)
  rw [candidate_utility₁, hm]
  simp only [outside, max_eq_right hz]
  by_cases h : total p.1 ≤ e
  · rw [max_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [max_eq_left (le_of_not_ge h), max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]

theorem candidate_feasible (c : ℝ) (r : Option ℝ) : (candidate c r).Feasible := by
  intro p
  dsimp only [candidate]
  cases winner r p with
  | none => norm_num [alloc₁, alloc₂]
  | some a => cases a <;> norm_num [alloc₁, alloc₂]

theorem candidate_mustSell (c : ℝ) : (candidate c none).MustSell := by
  apply Filter.Eventually.of_forall
  intro p
  dsimp only [candidate, winner]
  cases soldWinner p <;> norm_num [alloc₁, alloc₂]

theorem candidate_regular (c : ℝ) (r : Option ℝ) : (candidate c r).Regular := by
  refine ⟨measurable_winner_branches r (fun o _ => alloc₁ o) (fun _ => measurable_const),
    measurable_winner_branches r (fun o _ => alloc₂ o) (fun _ => measurable_const),
    measurable_winner_branches r (fun o p => price₁ c r p.2 o)
      (fun o => (continuous_price₁ c r o).measurable),
    measurable_winner_branches r (fun o p => price₂ c r p.1 o)
      (fun o => (continuous_price₂ c r o).measurable), ?_, ?_⟩
  · exact integrable_winner_branches r (fun o p => price₁ c r p.2 o)
      (fun o => (continuous_price₁ c r o).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  · exact integrable_winner_branches r (fun o p => price₂ c r p.1 o)
      (fun o => (continuous_price₂ c r o).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

theorem candidate_admissible (c : ℝ) (r : Option ℝ) : (candidate c r).Admissible c :=
  ⟨candidate_regular c r, candidate_feasible c r, candidate_dsic c r, candidate_ir c r⟩

end
end ShiftedAuction
