import ShiftedAuction.Cells
import ShiftedAuction.Certificate

/-! The two labels of the candidate give identical utility functions at fixed
opponent. Its allocation field commutes with exchanging bidders off a null set.
Competitors remain completely asymmetric. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory Menu Sale

def Sale.swap : Sale → Sale
  | bundle₁ => bundle₂
  | bundle₂ => bundle₁
  | split₁₂ => split₂₁
  | split₂₁ => split₁₂

private theorem total_order_of_winner {y z : Bid} {a : Sale} (h : soldWinner (y,z) = a) :
    total y ≤ soldScore a (y,z) ∧ total z ≤ soldScore a (y,z) := by
  have he := soldWinner_score (y,z)
  rw [h] at he
  exact ⟨(soldScore_le (y,z) bundle₁).trans_eq he.symm,(soldScore_le (y,z) bundle₂).trans_eq he.symm⟩

theorem soldWinner_swap_ae_rule {y z : Bid} (hne : total y ≠ total z) :
    soldWinner (z,y) = (soldWinner (y,z)).swap := by
  have h₁ : soldWinner (z,y) = split₂₁ ↔ soldWinner (y,z) = split₁₂ := by
    rw [soldWinner_split₂₁_iff,soldWinner_split₁₂_iff]
  have h₂ : soldWinner (z,y) = split₁₂ ↔ soldWinner (y,z) = split₂₁ := by
    rw [soldWinner_split₁₂_iff,soldWinner_split₂₁_iff]
  cases hw : soldWinner (y,z) with
  | split₁₂ => exact h₁.mpr hw
  | split₂₁ => exact h₂.mpr hw
  | bundle₁ =>
    cases hr : soldWinner (z,y) with
    | bundle₂ => rfl
    | bundle₁ => exact (hne (le_antisymm (total_order_of_winner hr).2 (total_order_of_winner hw).2)).elim
    | split₁₂ => simp [hw] at h₂; exact (h₂ hr).elim
    | split₂₁ => simp [hw] at h₁; exact (h₁ hr).elim
  | bundle₂ =>
    cases hr : soldWinner (z,y) with
    | bundle₁ => rfl
    | bundle₂ => exact (hne (le_antisymm (total_order_of_winner hw).1 (total_order_of_winner hr).1)).elim
    | split₁₂ => simp [hw] at h₂; exact (h₂ hr).elim
    | split₂₁ => simp [hw] at h₁; exact (h₁ hr).elim

theorem saleWeights_swap {c r S} {y z : Bid} (hne : total y ≠ total z) :
    (saleWeights c r S).second (z,y) = (saleWeights c r S).first (y,z) := by
  have hw : winner r (z,y) = (winner r (y,z)).map Sale.swap := by
    cases r with
    | none => simp [winner,soldWinner_swap_ae_rule hne]
    | some e =>
      simp only [winner,soldMax_swap y z]
      split <;> simp [soldWinner_swap_ae_rule hne]
  cases h : winner r (y,z) with
  | none => simp [saleWeights,hw,h,outcomeWeights]
  | some a => cases a <;> simp [saleWeights,hw,h,Sale.swap,outcomeWeights] <;> rfl

theorem ae_level_ne (s : ℝ) : ∀ᵐ y : Bid, total y ≠ s := by
  have hm : MeasurableSet {y : Bid | total y ≠ s} :=
    (measurableSet_eq_fun (by unfold total; fun_prop) measurable_const).compl
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards with a
  by_cases hex : ∃ b : Coordinate, (b:ℝ) = s-a
  · obtain ⟨b,hb⟩ := hex
    filter_upwards [Measure.ae_ne (volume : Measure Coordinate) b] with v hne
    intro he
    apply hne
    apply Subtype.ext
    change (a:ℝ)+(v:ℝ) = s at he
    linarith
  · filter_upwards with b
    intro he
    apply hex
    exact ⟨b,by change (a:ℝ)+(b:ℝ) = s at he; linarith⟩

theorem candidate_opponent_symmetry (c : ℝ) (r : Option ℝ) (y z : Bid) :
    (candidate c r).utility₁ c y (y,z) = (candidate c r).utility₂ c y (z,y) := by
  rw [candidate_utility₁ c r (y,z),candidate_utility₂ c r (z,y)]
  cases r <;> simp [best,soldMax_swap y z]

theorem certificate_of_first_slices (c : ℝ) (r : Option ℝ) (S : Bid → Bid → Allocation)
    (hi : Integrable (saleWeights c r S).first volume)
    (hs : ∀ᵐ z : Bid, Nonempty (SliceCertificate c (fun y => (saleWeights c r S).first (y,z))
      ((candidate c r).slice₁ (candidate_feasible c r) z))) :
    AuctionCertificate c r (saleWeights c r S) := by
  let w := saleWeights c r S
  have off : ∀ᵐ q : Profile, total q.2 ≠ total q.1 := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun q : Profile => total q.2 ≠ total q.1)
      (measurableSet_eq_fun (by unfold total; fun_prop) (by unfold total; fun_prop)).compl).mpr
    exact Filter.Eventually.of_forall fun z => ae_level_ne (total z)
  have hswap : ∀ᵐ q : Profile, w.second q = w.first q.swap := by
    filter_upwards [off] with q hq
    exact saleWeights_swap hq
  refine ⟨hi,?_,hs,?_⟩
  · apply (integrable_swap_iff.mpr hi).congr
    filter_upwards [hswap] with p hp
    exact hp.symm
  · filter_upwards [hs] with z ⟨cz⟩
    refine ⟨⟨cz.loser,?_,cz.nonpos,?_⟩⟩
    · intro v hv
      rw [cz.law v hv]
      apply congrArg (fun b => b+cz.loser v)
      apply integral_congr_ae
      filter_upwards [ae_level_ne (total z)] with y hy
      rw [saleWeights_swap hy]
    · intro v hv hz
      apply cz.support v hv
      intro y hy
      exact hz y ((candidate_opponent_symmetry c r y z).symm.trans hy)

end ShiftedAuction
