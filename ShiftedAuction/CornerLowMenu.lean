import ShiftedAuction.Certificate
import ShiftedAuction.NoSale
import Mathlib.Tactic

/-! Exact menu weights and support of the losing functional when the
opponent's value is at most the reserve. -/
namespace ShiftedAuction
noncomputable section
open MeasureTheory Set Menu Sale

theorem noSaleAction_support {c e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1)
    {φ : ℝ × ℝ → ℝ} (hzero : ∀ y : Bid, total y ≤ e → φ (bidPoint y) = 0) :
    noSaleAction c e φ = 0 := by
  have hz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ e) : φ (x,y) = 0 := by
    let a : Coordinate := ⟨x,hx,by linarith⟩
    let b : Coordinate := ⟨y,hy,by linarith⟩
    exact hzero (a,b) hxy
  have h₀ : φ (0,0) = 0 := hz le_rfl le_rfl (by linarith)
  have harea : (∫ q in Boundary.levelCell 0 e (fun _ => 0) id, φ q) = 0 := by
    have ha : φ =ᵐ[volume.restrict (Boundary.levelCell 0 e (fun _ => 0) id)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem (Boundary.measurableSet_levelCell (a := 0) (b := e)
        (lo := fun _ => 0) measurable_const measurable_id)] with q hq
      have hx : 0 ≤ q.1 := hq.2.1.le
      have hy : 0 ≤ q.2 := by have hh : q.1 ≤ q.1+q.2 := hq.2.2; linarith
      exact hz hx hy hq.1.2
    rw [integral_congr_ae ha,integral_zero]
  have haxis : (∫ t in (0:ℝ)..e, φ (t,0)+φ (0,t)) = 0 := by
    apply Eq.trans _ (intervalIntegral.integral_zero (a := 0) (b := e) (μ := volume) (E := ℝ))
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le he] at ht
    dsimp only
    rw [hz ht.1 le_rfl (by simpa using ht.2), hz le_rfl ht.1 (by simpa using ht.2), zero_add]
  simp [noSaleAction,h₀,harea,haxis]

private theorem low_bidder_utility {c e : ℝ} (he : e ≤ 1/3) {z y : Bid}
    (hz : total z ≤ e) (hy : total y ≤ e) :
    ((candidate c (some e)).slice₁ (candidate_feasible c _) z).utility c y = 0 ∧
    ((candidate c (some e)).slice₂ (candidate_feasible c _) z).utility c y = 0 := by
  have h₁ := (winner_none_iff e he (y,z)).mpr ⟨hy,hz⟩
  have h₂ := (winner_none_iff e he (z,y)).mpr ⟨hz,hy⟩
  change valuation c y (alloc₁ (winner (some e) (y,z))) - price₁ c (some e) z (winner (some e) (y,z)) = 0 ∧
    valuation c y (alloc₂ (winner (some e) (z,y))) - price₂ c (some e) z (winner (some e) (z,y)) = 0
  simp [h₁,h₂,alloc₁,alloc₂,price₁,price₂,valuation,outside,max_eq_right hz]

theorem noSale_support_first {c e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1/3)
    {z : Bid} (hz : total z ≤ e) {φ : ℝ × ℝ → ℝ}
    (hstar : ∀ y : Bid, ((candidate c (some e)).slice₁ (candidate_feasible c _) z).utility c y = 0 →
      φ (bidPoint y) = 0) : noSaleAction c e φ = 0 :=
  noSaleAction_support he (by linarith) (fun y hy => hstar y (low_bidder_utility hsmall hz hy).1)

theorem noSale_support_second {c e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1/3)
    {z : Bid} (hz : total z ≤ e) {φ : ℝ × ℝ → ℝ}
    (hstar : ∀ y : Bid, ((candidate c (some e)).slice₂ (candidate_feasible c _) z).utility c y = 0 →
      φ (bidPoint y) = 0) : noSaleAction c e φ = 0 :=
  noSaleAction_support he (by linarith) (fun y hy => hstar y (low_bidder_utility hsmall hz hy).2)

/-- Above reserve the high bidder is the bundle winner, including when the
opponent's level equals the reserve. -/
theorem lowOpponent_winners {e : ℝ} (hsmall : e ≤ 1/3) {z y : Bid} (hz : total z ≤ e)
    (hy : e < total y) :
    winner (some e) (y,z) = some bundle₁ ∧ winner (some e) (z,y) = some bundle₂ := by
  have hzy := hz.trans_lt hy
  have ss : splitMax (y,z) ≤ total y ∧ splitMax (z,y) ≤ total y := by
    unfold splitMax soldScore total
    unfold total at hz
    constructor <;> apply max_le <;> dsimp <;>
      linarith [y.1.property.1,y.2.property.1,z.1.property.1,z.2.property.1]
  have b₁ : bundleMax (y,z) = total y := max_eq_left hzy.le
  have b₂ : bundleMax (z,y) = total y := max_eq_right hzy.le
  have s₁ : soldMax (y,z) = total y := by unfold soldMax; rw [b₁,max_eq_left ss.1]
  have s₂ : soldMax (z,y) = total y := by unfold soldMax; rw [b₂,max_eq_left ss.2]
  have hsplit₁ := ss.1.trans b₁.ge
  have hsplit₂ := ss.2.trans b₂.ge
  simp only [winner, s₁, s₂, ite_eq_right (not_le.mpr hy), soldWinner, ite_eq_left hsplit₁,
    ite_eq_left hsplit₂,soldScore,ite_eq_left hzy.le,ite_eq_right (not_le.mpr hzy)]
  change some (if total z ≤ total y then bundle₁ else bundle₂) = some bundle₁ ∧
    some (if total y ≤ total z then bundle₁ else bundle₂) = some bundle₂
  simp [hzy.le,not_le.mpr hzy]

/-- The unshifted slice weights of both possible bidder labels are the
same function for a fixed low opponent. -/
theorem lowOpponent_weights {c e : ℝ} (hsmall : e ≤ 1/3) (S : Bid → Bid → Allocation)
    {z : Bid} (hz : total z ≤ e) (y : Bid) :
    let v := if total y ≤ e then (-c,-c) else S y z
    unshift c ((saleWeights c (some e) S).first (y,z)) = v ∧
      unshift c ((saleWeights c (some e) S).second (z,y)) = v := by
  by_cases hy : total y ≤ e
  · have h₁ := (winner_none_iff e hsmall (y,z)).mpr ⟨hy,hz⟩
    have h₂ := (winner_none_iff e hsmall (z,y)).mpr ⟨hz,hy⟩
    simp [saleWeights,h₁,h₂,outcomeWeights,unshift,hy]
  · obtain ⟨h₁,h₂⟩ := lowOpponent_winners hsmall hz (lt_of_not_ge hy)
    simp only [hy, ↓reduceIte, saleWeights,h₁,h₂,outcomeWeights,unshift]
    change ((S y z).1+c-c, (S y z).2+c-c) = S y z ∧ ((S y z).1+c-c, (S y z).2+c-c) = S y z
    simp

end
end ShiftedAuction
