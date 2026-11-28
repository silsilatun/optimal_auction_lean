import ShiftedAuction.Mechanism
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! A reciprocal winner level is integrable even when the reserve is absent. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory Set

private theorem inverse_sqrt_coordinate :
    Integrable (fun x : Coordinate => (Real.sqrt (x:ℝ))⁻¹) volume := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-(1/2):ℝ)) (Icc (0:ℝ) 1) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    norm_num
  have hc := (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp h
  change Integrable (fun x : Coordinate => (x:ℝ) ^ (-(1/2):ℝ)) volume at hc
  exact hc.congr (Filter.Eventually.of_forall (fun x => by
    change (x:ℝ)^(-(1/2):ℝ) = (Real.sqrt (x:ℝ))⁻¹
    rw [Real.rpow_neg x.property.1,← Real.sqrt_eq_rpow]))

theorem reciprocal_level_integrable : Integrable (fun y : Bid => (Menu.total y)⁻¹) volume := by
  have hprod := inverse_sqrt_coordinate.mul_prod inverse_sqrt_coordinate
  apply hprod.mono' (by unfold Menu.total; fun_prop)
  have hx : ∀ᵐ y : Bid, y.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.tendsto_ae (Measure.ae_ne _ 0)
  have hy : ∀ᵐ y : Bid, y.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.tendsto_ae (Measure.ae_ne _ 0)
  filter_upwards [hx,hy] with y h₁ h₂
  have hp (t : Coordinate) (ht : t ≠ 0) : 0 < (t:ℝ) := by
    apply lt_of_le_of_ne t.property.1
    exact fun he => ht (Subtype.ext he.symm)
  have ha := Real.sqrt_pos.mpr (hp _ h₁)
  have hb := Real.sqrt_pos.mpr (hp _ h₂)
  have hl : Real.sqrt (y.1:ℝ)*Real.sqrt (y.2:ℝ) ≤ Menu.total y := by
    unfold Menu.total
    nlinarith only [sq_nonneg (Real.sqrt (y.1:ℝ)-Real.sqrt (y.2:ℝ)),
      Real.sq_sqrt y.1.property.1, Real.sq_sqrt y.2.property.1,mul_nonneg ha.le hb.le]
  have hs := (mul_pos ha hb).trans_le hl
  change ‖(Menu.total y)⁻¹‖ ≤ (Real.sqrt (y.1:ℝ))⁻¹ * (Real.sqrt (y.2:ℝ))⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le),← mul_inv]
  exact inv_anti₀ (mul_pos ha hb) hl

/-- This is the integrable envelope used when either participant can be the winner. -/
theorem profile_reciprocal_integrable (a b : ℝ) :
    Integrable (fun p : Profile => a + b*((Menu.total p.1)⁻¹+(Menu.total p.2)⁻¹)) volume := by
  have hl := reciprocal_level_integrable.comp_fst (volume : Measure Bid)
  have hr := reciprocal_level_integrable.comp_snd (volume : Measure Bid)
  exact (integrable_const a).add ((hl.add hr).const_mul b)

end ShiftedAuction
