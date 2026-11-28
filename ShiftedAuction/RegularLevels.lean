import ShiftedAuction.Fields
import ShiftedAuction.Symmetry
import ShiftedAuction.SmoothOuter
import ShiftedAuction.HighFloor

/-! Passing from regular winner levels to the original product distribution. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory Menu OuterField

theorem ae_avoid_levels (E : Finset ℝ) : ∀ᵐ y : Bid, total y ∉ E := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert s E _ ih =>
    filter_upwards [ae_level_ne s, ih] with y hs hE
    simpa only [Finset.mem_insert, not_or] using And.intro hs hE

theorem ae_profile_avoid_levels (E : Finset ℝ) :
    ∀ᵐ p : Profile, total p.1 ∉ E ∧ total p.2 ∉ E := by
  have h := ae_avoid_levels E
  have h₁ : ∀ᵐ p : Profile, total p.1 ∉ E :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Bid))
      (ν := (volume : Measure Bid))).tendsto_ae h
  have h₂ : ∀ᵐ p : Profile, total p.2 ∉ E :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Bid))
      (ν := (volume : Measure Bid))).tendsto_ae h
  exact h₁.and h₂

/-- In the upper triangle the physical field already has both floors. In the
lower triangle only the open intervals between successive weight knots enter. -/
theorem reserve_floor_of_regular_lower {c : ℝ} (hc : criticalShift ≤ c)
    (hlo : ∀ h l : Bid, interfaceLevel < total h → total h < 1 →
      total h ∉ interiorKnots → l ∈ loserPolygon h →
      -interfaceInv ≤ (field outerWeight (bidPoint h) (bidPoint l)).1 ∧
      -interfaceInv ≤ (field outerWeight (bidPoint h) (bidPoint l)).2) :
    ∀ᵐ p : Profile, BundleFloor c (some (reserve c)) (reserveField c) p := by
  let E := insert 2 (insert 1 interiorKnots)
  filter_upwards [ae_profile_avoid_levels E] with p hp
  apply reserve_bundle_floor hc
  intro h l he hZ hl _
  have regular : total h ∉ E := by
    rcases he with rfl | rfl
    · exact hp.1
    · exact hp.2
  simp only [E, Finset.mem_insert, not_or] at regular
  have hu : total h < 2 := lt_of_le_of_ne
    (by unfold total; linarith [h.1.property.2,h.2.property.2]) regular.1
  have hF : -interfaceInv ≤ (field outerWeight (bidPoint h) (bidPoint l)).1 ∧
      -interfaceInv ≤ (field outerWeight (bidPoint h) (bidPoint l)).2 := by
    rcases lt_or_gt_of_ne regular.2.1 with hs | hs
    · exact hlo h l hZ hs regular.2.2 hl
    · exact high_component_floor _ hs hu hl.1 h.1.property h.2.property
        l.1.property.2 l.2.property.2
  have hc' := neg_le_neg (interfaceInv_lt_criticalShift.le.trans hc)
  exact ⟨hc'.trans hF.1, hc'.trans hF.2⟩

end ShiftedAuction
