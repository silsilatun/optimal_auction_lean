import ShiftedAuction.SquareRevenue
import ShiftedAuction.Dominance

/-! Weak duality from the two separate integration-by-parts bounds on type slices. -/
noncomputable section
open MeasureTheory
namespace ShiftedAuction
namespace BidderWeights

def score₁ (w : BidderWeights) (M : Mechanism) (p : Profile) : ℝ :=
  (M.q₁ p).1 * (w.first p).1 + (M.q₁ p).2 * (w.first p).2
def score₂ (w : BidderWeights) (M : Mechanism) (p : Profile) : ℝ :=
  (M.q₂ p).1 * (w.second p).1 + (M.q₂ p).2 * (w.second p).2

theorem score_decomposition (w : BidderWeights) (M : Mechanism) (p : Profile) :
    w.score M p = w.score₁ M p + w.score₂ M p := by unfold score score₁ score₂; ring

/-- A pointwise maximizer of feasible virtual revenue is a revenue maximizer when
the two one-agent integration-by-parts estimates hold. This formulation accommodates
the curved winner interfaces in §7. -/
theorem revenue_comparison (w : BidderWeights) {M star : Mechanism} {c : ℝ}
    (hM : M.Admissible c) (hS : star.Admissible c)
    (hint₁ : Integrable (fun p => w.score₁ M p - w.score₁ star p) volume)
    (hint₂ : Integrable (fun p => w.score₂ M p - w.score₂ star p) volume)
    (hbid₁ : ∀ᵐ z : Bid, let m := M.slice₁ hM.2.1 z
      let mstar := star.slice₁ hS.2.1 z
      c*m.sales + m.boundaryRevenue c - (c*mstar.sales + mstar.boundaryRevenue c)
        ≤ ∫ y : Bid, w.score₁ M (y,z) - w.score₁ star (y,z))
    (hbid₂ : ∀ᵐ y : Bid, let m := M.slice₂ hM.2.1 y
      let mstar := star.slice₂ hS.2.1 y
      c*m.sales + m.boundaryRevenue c - (c*mstar.sales + mstar.boundaryRevenue c)
        ≤ ∫ z : Bid, w.score₂ M (y,z) - w.score₂ star (y,z))
    (hscore : ∀ᵐ p : Profile, w.score M p ≤ w.score star p) :
    M.revenue ≤ star.revenue := by
  let d₁ := fun p => M.t₁ p - star.t₁ p
  let d₂ := fun p => M.t₂ p - star.t₂ p
  let v₁ := fun p => w.score₁ M p - w.score₁ star p
  let v₂ := fun p => w.score₂ M p - w.score₂ star p
  have hp₁ : Integrable M.t₁ ((volume : Measure Bid).prod volume) := hM.1.2.2.2.2.1
  have hp₂ : Integrable M.t₂ ((volume : Measure Bid).prod volume) := hM.1.2.2.2.2.2
  have hs₁ : Integrable star.t₁ ((volume : Measure Bid).prod volume) := hS.1.2.2.2.2.1
  have hs₂ : Integrable star.t₂ ((volume : Measure Bid).prod volume) := hS.1.2.2.2.2.2
  have hd₁ : Integrable d₁ ((volume : Measure Bid).prod volume) := hp₁.sub hs₁
  have hd₂ : Integrable d₂ ((volume : Measure Bid).prod volume) := hp₂.sub hs₂
  have hv₁ : Integrable v₁ ((volume : Measure Bid).prod volume) := hint₁
  have hv₂ : Integrable v₂ ((volume : Measure Bid).prod volume) := hint₂
  have h₁ : (∫ p : Profile, d₁ p) ≤ ∫ p : Profile, v₁ p := by
    calc
      _ = ∫ z : Bid, ∫ y : Bid, d₁ (y,z) := integral_prod_symm d₁ hd₁
      _ ≤ ∫ z : Bid, ∫ y : Bid, v₁ (y,z) := by
        apply integral_mono_ae hd₁.integral_prod_right hv₁.integral_prod_right
        filter_upwards [hp₁.prod_left_ae, hs₁.prod_left_ae, hbid₁] with z hm hs h
        have hm' := (M.slice₁ hM.2.1 z).payment_identity (M.slice₁_ic _ hM.2.2.1 z)
          (hM.1.1.comp (measurable_id.prodMk measurable_const)) hm
        have hs' := (star.slice₁ hS.2.1 z).payment_identity (star.slice₁_ic _ hS.2.2.1 z)
          (hS.1.1.comp (measurable_id.prodMk measurable_const)) hs
        change (∫ y : Bid, M.t₁ (y,z) - star.t₁ (y,z)) ≤ _
        rw [integral_sub hm hs]
        exact (hm'.symm ▸ hs'.symm ▸ h)
      _ = _ := (integral_prod_symm v₁ hv₁).symm
  have h₂ : (∫ p : Profile, d₂ p) ≤ ∫ p : Profile, v₂ p := by
    calc
      _ = ∫ y : Bid, ∫ z : Bid, d₂ (y,z) := integral_prod d₂ hd₂
      _ ≤ ∫ y : Bid, ∫ z : Bid, v₂ (y,z) := by
        apply integral_mono_ae hd₂.integral_prod_left hv₂.integral_prod_left
        filter_upwards [hp₂.prod_right_ae, hs₂.prod_right_ae, hbid₂] with y hm hs h
        have hm' := (M.slice₂ hM.2.1 y).payment_identity (M.slice₂_ic _ hM.2.2.1 y)
          (hM.1.2.1.comp (measurable_const.prodMk measurable_id)) hm
        have hs' := (star.slice₂ hS.2.1 y).payment_identity (star.slice₂_ic _ hS.2.2.1 y)
          (hS.1.2.1.comp (measurable_const.prodMk measurable_id)) hs
        change (∫ z : Bid, M.t₂ (y,z) - star.t₂ (y,z)) ≤ _
        rw [integral_sub hm hs]
        exact (hm'.symm ▸ hs'.symm ▸ h)
      _ = _ := (integral_prod v₂ hv₂).symm
  have hvirtual : (∫ p : Profile, v₁ p) + (∫ p : Profile, v₂ p) ≤ 0 := by
    rw [← integral_add hint₁ hint₂]
    apply integral_nonpos_of_ae
    filter_upwards [hscore] with p hp
    rw [w.score_decomposition, w.score_decomposition] at hp
    dsimp [v₁, v₂]
    linarith
  have h := (add_le_add h₁ h₂).trans hvirtual
  have hm₁ : Integrable M.t₁ volume := hp₁
  have hm₂ : Integrable M.t₂ volume := hp₂
  have hstar₁ : Integrable star.t₁ volume := hs₁
  have hstar₂ : Integrable star.t₂ volume := hs₂
  unfold d₁ d₂ at h
  rw [integral_sub hm₁ hstar₁, integral_sub hm₂ hstar₂] at h
  unfold Mechanism.revenue
  rw [integral_add hm₁ hm₂, integral_add hstar₁ hstar₂]
  linarith

end BidderWeights
end ShiftedAuction
