import ShiftedAuction.FieldMeasurability
import ShiftedAuction.ExteriorEnvelope

/-! Integrability in the four original independent coordinates, including
the singularity of the no-reserve construction. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory Set Menu Sale OuterField

private def exceptional : Finset ℝ := insert 0 (insert 1 (insert 2 interiorKnots))

private theorem regular_total (h : Bid) (hr : total h ∉ exceptional) :
    0 < total h ∧ total h < 2 ∧ total h ≠ 1 ∧ total h ∉ interiorKnots := by
  simp only [exceptional,Finset.mem_insert,not_or] at hr
  exact ⟨lt_of_le_of_ne (by unfold total; linarith [h.1.property.1,h.2.property.1]) (Ne.symm hr.1),
    lt_of_le_of_ne (by unfold total; linarith [h.1.property.2,h.2.property.2]) hr.2.2.1,hr.2.1,hr.2.2.2⟩

private theorem sold_order {r : Option ℝ} {p : Profile} {a : Sale} (hw : winner r p = some a) :
    total p.1 ≤ soldScore a p ∧ total p.2 ≤ soldScore a p := by
  have h : soldWinner p = a := by
    cases r with
    | none => exact Option.some.inj hw
    | some e =>
      by_cases he : soldMax p ≤ e
      · simp [winner,he] at hw
      · simpa only [winner,ite_eq_right he,Option.some.injEq] using hw
  have hm := soldWinner_score p
  rw [h] at hm
  exact ⟨(soldScore_le p bundle₁).trans_eq hm.symm,(soldScore_le p bundle₂).trans_eq hm.symm⟩

private theorem bundle_envelope {r : Option ℝ} {S : Bid → Bid → Allocation} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ h l : Bid, total h ∉ exceptional → total l ≤ total h → ‖S h l‖ ≤ K+(total h)⁻¹) :
    ∀ᵐ p : Profile, ‖bundlePart r S p‖ ≤ K+1*((total p.1)⁻¹+(total p.2)⁻¹) := by
  filter_upwards [ae_profile_avoid_levels exceptional] with p hp
  have i := inv_nonneg.mpr (regular_total _ hp.1).1.le
  have j := inv_nonneg.mpr (regular_total _ hp.2).1.le
  cases hw : winner r p with
  | none => simp only [bundlePart,hw,Prod.norm_def,norm_zero,max_self]; linarith
  | some a =>
    have ho := sold_order hw
    cases a with
    | bundle₁ =>
      simp only [bundlePart,hw]
      linarith only [hb p.1 p.2 hp.1 ho.2,j]
    | bundle₂ =>
      simp only [bundlePart,hw]
      linarith only [hb p.2 p.1 hp.2 ho.1,i]
    | split₁₂ | split₂₁ => simp only [bundlePart,hw,Prod.norm_def,norm_zero,max_self]; linarith

theorem mustSell_weights_integrable (c : ℝ) :
    Integrable (saleWeights c none mustSellField).first volume ∧
      Integrable (saleWeights c none mustSellField).second volume := by
  obtain ⟨K,hk,hK⟩ := exterior_norm_bound
  apply saleWeights_integrable_of_bound (bundlePart_measurable _ mustSellField_measurable)
    (bundle_envelope (K := K) (by linarith) ?_)
  intro h l hr hl
  obtain ⟨h₀,ht,ho,hN⟩ := regular_total _ hr
  have hne : total h ≠ 1/8 := fun eq => hN (by rw [eq]; simp [interiorKnots])
  rcases lt_or_gt_of_ne hne with hsmall | hlarge
  · have hρ : 1/3 ≤ rho (bidPoint l) := by change 1/3 ≤ 2-total l; linarith
    exact (radial_norm_le h.1.property.1 h.2.property.1 h₀ hsmall hρ).trans
      (by change 2+(total h)⁻¹ ≤ K+(total h)⁻¹; linarith)
  · exact (hK tableWeight (bidPoint h) (bidPoint l) hlarge.le ht ho hl h.1.property h.2.property l.1.property l.2.property
      (table_bounded_weight hlarge hN)).trans (le_add_of_nonneg_right (inv_nonneg.mpr h₀.le))

private theorem corner_uniform (c : ℝ) (h l : Bid) :
    ‖Boundary.cornerField interfaceLevel (reserve c) (total h) h.1 (total l)‖ ≤
      12 + (reserve c)⁻¹ + |(interfaceLevel)⁻¹| + |reserve c| := by
  let t := max (reserve c) (total l)
  have he := reserve_pos c
  have het : reserve c ≤ t := le_max_left .. 
  have hp := he.trans_le het
  have hn : 0 ≤ total h := by unfold total; linarith [h.1.property.1,h.2.property.1]
  have hU : total h ≤ 2 := by unfold total; linarith [h.1.property.2,h.2.property.2]
  have ht : t ≤ |reserve c|+2 := max_le (by linarith [le_abs_self (reserve c)])
    (by unfold total; linarith [l.1.property.2,l.2.property.2,abs_nonneg (reserve c)])
  have hI := inv_anti₀ he het
  have hZ := interfaceLevel_bounds
  have hi := abs_nonneg (interfaceLevel)⁻¹
  have he' := inv_nonneg.mpr he.le
  have hi' := inv_nonneg.mpr hp.le
  have hside : |Boundary.side interfaceLevel (total h)| ≤
      12+(reserve c)⁻¹+|interfaceLevel⁻¹|+|reserve c| := by
    unfold Boundary.side; rw [one_div,abs_le]
    constructor <;> linarith [le_abs_self interfaceLevel⁻¹,neg_abs_le interfaceLevel⁻¹,abs_nonneg (reserve c)]
  have hcenter : |Boundary.center (total h) t| ≤ 12+(reserve c)⁻¹+|interfaceLevel⁻¹|+|reserve c| := by
    unfold Boundary.center
    rw [one_div,mul_inv_rev,abs_le]
    constructor <;> linarith [abs_nonneg (reserve c)]
  simp only [Boundary.cornerField]
  split_ifs <;> simp only [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_le_iff] <;>
    first | exact ⟨hcenter,hcenter⟩ | exact ⟨hside,by positivity⟩ | exact ⟨by positivity,hside⟩

theorem reserve_weights_integrable (c : ℝ) :
    Integrable (saleWeights c (some (reserve c)) (reserveField c)).first volume ∧
      Integrable (saleWeights c (some (reserve c)) (reserveField c)).second volume := by
  obtain ⟨K,hk,hK⟩ := exterior_norm_bound
  let B := 12+(reserve c)⁻¹+|interfaceLevel⁻¹|+|reserve c|
  have hMax : 0 ≤ max K B := (show 0 ≤ K by linarith).trans (le_max_left ..)
  apply saleWeights_integrable_of_bound (bundlePart_measurable _ (reserveField_measurable c))
    (bundle_envelope hMax ?_)
  intro h l hr hl
  obtain ⟨h₀,ht,ho,hN⟩ := regular_total _ hr
  apply le_trans _ (le_add_of_nonneg_right (inv_nonneg.mpr h₀.le))
  unfold reserveField
  split_ifs with hz
  · exact (corner_uniform c h l).trans (le_max_right ..)
  · have hZ := (lt_of_not_ge hz).le
    exact (hK outerWeight (bidPoint h) (bidPoint l) (interfaceLevel_bounds.1.le.trans hZ) ht ho hl h.1.property h.2.property
      l.1.property l.2.property (reserve_bounded_weight hZ hN)).trans (le_max_left ..)

end ShiftedAuction
