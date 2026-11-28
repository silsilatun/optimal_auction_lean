import ShiftedAuction.Optimality
import Lean.Util.CollectAxioms

/-! Entry point for checking the reserve auction and its transitive axioms. -/
namespace ShiftedAuction

/-- For every admissible mechanism, including one that withholds items,
the reserve menu attains at least its expected revenue. -/
example (c : ℝ) (hc : criticalShift ≤ c) :
    (mstar c).Admissible c ∧
    (∀ M : Mechanism, M.Admissible c → M.revenue ≤ (mstar c).revenue) ∧
    (mstar c).revenue = 2*c + 637/810 + (reserve c)^3/12 + 3*(reserve c)^5/40 := by
  obtain ⟨⟨admissible, optimal⟩, revenue⟩ := mstar_optimality c hc
  exact ⟨admissible, optimal, revenue⟩

#print axioms mstar_optimality

open Lean in
run_cmd do
  let axioms ← collectAxioms ``mstar_optimality
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom in mstar_optimality: {ax}"

end ShiftedAuction
