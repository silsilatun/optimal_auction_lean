import ShiftedAuction.SquareGluing
import ShiftedAuction.OuterLoserSlices
import ShiftedAuction.CornerSmallOpponent
import ShiftedAuction.PhysicalIntegrability
import ShiftedAuction.ReserveFloor

noncomputable section
namespace ShiftedAuction
open Set MeasureTheory Menu Rows OuterField Boundary

theorem regular_opponents : ∀ᵐ z : Bid,
    0 < total z ∧ total z < 2 ∧ total z ≠ 1 ∧ total z ≠ 1/5 ∧ total z ∉ interiorKnots := by
  filter_upwards [ae_level_ne 0,ae_level_ne 2,ae_level_ne 1,ae_level_ne (1/5),ae_avoid_levels interiorKnots]
    with z h₀ h₂ h₁ h₅ hk
  exact ⟨lt_of_le_of_ne (add_nonneg z.1.property.1 z.2.property.1) h₀.symm,
    lt_of_le_of_ne (by dsimp [total]; linarith [z.1.property.2,z.2.property.2]) h₂,h₁,h₅,hk⟩

/-- Optimality of the reserve menu against all measurable randomized,
feasible, DSIC, ex-post individually rational mechanisms. -/
theorem mstar_optimality : MainTheorem := by
  intro c hc
  have hI := (reserve_weights_integrable c).1
  apply reserve_of_first_slices hc hI _ (reserve_floor hc)
  apply reserve_firstSlice_of_green
  · filter_upwards [ae_level_ne interfaceLevel] with z hn hz
    exact (belowInterface_certificates hc (lt_of_le_of_ne hz hn)).1
  · filter_upwards [hI.prod_left_ae,regular_opponents] with z hi ⟨hs,ht,h₁,h₅,hk⟩ hz
    apply full_square_law z outerWeight (unshift_integrable c hi) (reserve_vector hc hz)
      hs ht h₁ h₅ (weight_differentiable_off_knots hs hk) (fun hlo => finite_low_signs hz.le hlo hk)
      (reserve_tie_exchange hs ht hk h₁)
    intro v hv hlo
    exact (reserve_low_winner (l:=bidPoint z) z.1.property.1 z.2.property.1 hz.le hlo.le hv).2

end ShiftedAuction
