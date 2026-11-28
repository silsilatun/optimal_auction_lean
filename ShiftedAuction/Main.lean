import ShiftedAuction.Mechanism
import ShiftedAuction.Threshold

/-! The reserve menu and its optimality among all admissible mechanisms. -/
noncomputable section
namespace ShiftedAuction

def mstar (c : ℝ) : Mechanism := candidate c (some (reserve c))
theorem mstar_admissible (c : ℝ) : (mstar c).Admissible c :=
  candidate_admissible c _

/-- Optimality among all measurable randomized feasible DSIC and ex-post IR rules. -/
def RevenueOptimal (c : ℝ) (star : Mechanism) : Prop :=
  star.Admissible c ∧ ∀ M : Mechanism, M.Admissible c → M.revenue ≤ star.revenue

def MainTheorem : Prop :=
  ∀ c : ℝ, criticalShift ≤ c → RevenueOptimal c (mstar c) ∧
    (mstar c).revenue = 2*c + 637/810 + (reserve c)^3/12 + 3*(reserve c)^5/40

end ShiftedAuction
