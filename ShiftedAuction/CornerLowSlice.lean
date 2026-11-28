import ShiftedAuction.CornerNoSale
import ShiftedAuction.CornerSquare
import ShiftedAuction.CornerLowMenu
import ShiftedAuction.Fields
import Mathlib.Tactic

/-! The fixed-opponent slice theorem below reserve. Its exterior premise
concerns only the actual outer field on the region above the interface.
All integrals below the interface are supplied by the corner identities. -/
namespace ShiftedAuction.Boundary
noncomputable section
open MeasureTheory Set Menu

def lowVector (c : ℝ) (z : Bid) (q : ℝ × ℝ) : Allocation :=
  if q.1+q.2 ≤ reserve c then (-c,-c)
  else if q.1+q.2 ≤ interfaceLevel then cornerField interfaceLevel (reserve c) (q.1+q.2) q.1 (total z)
  else OuterField.field outerWeight q (bidPoint z)

private theorem fderiv_pair (φ : ℝ × ℝ → ℝ) (q u : ℝ × ℝ) :
    fderiv ℝ φ q u = u.1*partialX φ q + u.2*partialY φ q := by
  obtain ⟨x,y⟩ := u
  change fderiv ℝ φ q (x,y) = x * fderiv ℝ φ q (1,0) + y * fderiv ℝ φ q (0,1)
  rw [show (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem lowVector_weights {c : ℝ} {z : Bid} (hsmall : reserve c ≤ 1/3)
    (hz : total z ≤ reserve c) (y : Bid) :
    unshift c ((saleWeights c (some (reserve c)) (reserveField c)).first (y,z)) =
      lowVector c z (bidPoint y) ∧
    unshift c ((saleWeights c (some (reserve c)) (reserveField c)).second (z,y)) =
      lowVector c z (bidPoint y) := by
  exact lowOpponent_weights hsmall (reserveField c) hz y

theorem lowOpponent_slice_laws {c : ℝ} {z : Bid} (hc : criticalShift ≤ c)
    (hz : total z ≤ reserve c)
    (hintegr : ∀ φ : ℝ × ℝ → ℝ, LipschitzWith 2 φ →
      IntegrableOn (fun q => fderiv ℝ φ q (lowVector c z q)) bidSquare)
    (hout : ∀ φ : ℝ × ℝ → ℝ, LipschitzWith 2 φ →
      (∫ q in aboveLevel interfaceLevel, fderiv ℝ φ q (OuterField.field outerWeight q (bidPoint z))) =
        (∫ b : Coordinate, φ (1,b)) + (∫ a : Coordinate, φ (a,1)) -
        levelTrace interfaceLevel * (∫ x in (0:ℝ)..interfaceLevel, φ (x,interfaceLevel-x)) -
        3 * ∫ q in aboveLevel interfaceLevel, φ q) :
    let w := saleWeights c (some (reserve c)) (reserveField c)
    HasSliceLaw (fun y => unshift c (w.first (y,z))) (noSaleAction c (reserve c)) ∧
    HasSliceLaw (fun y => unshift c (w.second (z,y))) (noSaleAction c (reserve c)) := by
  let e := reserve c
  let Z := interfaceLevel
  let T := levelCell 0 e (fun _ => 0) id
  let W := levelCell e Z (fun _ => 0) id
  let O := aboveLevel Z
  have heZ : reserve c < interfaceLevel := by
    have hr := reserve_antitone hc
    rw [reserve_criticalShift] at hr
    linarith [criticalReserve_lt_half_interface,interfaceLevel_bounds.1]
  have he := (reserve_pos c).le
  have hZ : Z ≤ 1/3 := by dsimp [Z]; linarith [interfaceLevel_bounds.2]
  have hZ1 : Z ≤ 1 := by linarith
  have hs : reserve c ≤ 1/3 := heZ.le.trans hZ
  have generic : HasSliceLaw (fun y => lowVector c z (bidPoint y)) (noSaleAction c e) := by
    intro φ hφ
    let G := fun q : ℝ × ℝ => fderiv ℝ φ q (lowVector c z q)
    have hT : (∫ q in T,G q) = ∫ q in T,physicalFlux φ (fun _ => -c) (fun _ => -c) q := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_levelCell (a := 0) (b := e)
        (lo := fun _ => 0) measurable_const measurable_id)] with q hq
      have hlow : q.1+q.2 ≤ reserve c := hq.1.2
      simp only [G,lowVector,ite_eq_left hlow,fderiv_pair,physicalFlux]
    have hW : (∫ q in W,G q) = ∫ q in W,cornerPhysicalFlux Z e (total z) φ q := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_levelCell (a := e) (b := Z)
        (lo := fun _ => 0) measurable_const measurable_id)] with q hq
      have h₁ : ¬q.1+q.2 ≤ reserve c := not_le.mpr hq.1.1
      have h₂ : q.1+q.2 ≤ interfaceLevel := hq.1.2
      simp only [G,lowVector,ite_eq_right h₁,ite_eq_left h₂,fderiv_pair,cornerPhysicalFlux,Z,e]
    have mO : MeasurableSet O := (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    have hO : (∫ q in O,G q) =
        ∫ q in O, fderiv ℝ φ q (OuterField.field outerWeight q (bidPoint z)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem mO] with q hq
      have h₁ : ¬q.1+q.2 ≤ reserve c := not_le.mpr (heZ.trans hq.2)
      have h₂ : ¬q.1+q.2 ≤ interfaceLevel := not_le.mpr hq.2
      simp only [G,lowVector,ite_eq_right h₁,ite_eq_right h₂]
    have sumG := bidSquare_split_levels he heZ.le hZ1 (hintegr φ hφ)
    change (∫ q in bidSquare,G q) = (∫ q in T,G q)+(∫ q in W,G q)+∫ q in O,G q at sumG
    rw [hT,hW,hO,hout φ hφ] at sumG
    have iφ := hφ.continuous.continuousOn.integrableOn_compact
      (show IsCompact bidSquare from isCompact_Icc.prod isCompact_Icc) (μ := volume)
    have sumφ := bidSquare_split_levels he heZ.le hZ1 iφ
    have inner := lowOpponent_innerSlice hz heZ hZ hφ
    dsimp only at inner
    unfold squareFunctional
    change _ = (∫ y : Bid,G (bidPoint y)) + noSaleAction c e φ
    rw [bid_integral_square φ, bid_integral_square G, sumG,sumφ]
    linarith only [inner]
  have eq₁ := funext (fun y => (lowVector_weights hs hz y).1)
  have eq₂ := funext (fun y => (lowVector_weights hs hz y).2)
  dsimp only
  rw [eq₁,eq₂]
  exact ⟨generic,generic⟩

/-- In the slice certificate the sign and support have no further analytic
premises for a low opponent. This applies to each bidder label separately. -/
theorem lowOpponent_certificates_of_law {c : ℝ} {z : Bid} (hc : criticalShift ≤ c)
    (hz : total z ≤ reserve c) {w₁ w₂ : Bid → Allocation}
    (h₁ : HasSliceLaw (fun y => unshift c (w₁ y)) (noSaleAction c (reserve c)))
    (h₂ : HasSliceLaw (fun y => unshift c (w₂ y)) (noSaleAction c (reserve c))) :
    Nonempty (SliceCertificate c w₁
      ((candidate c (some (reserve c))).slice₁ (candidate_feasible c _) z)) ∧
    Nonempty (SliceCertificate c w₂
      ((candidate c (some (reserve c))).slice₂ (candidate_feasible c _) z)) := by
  have hc₀ : 0 ≤ c := by linarith [interfaceInv_bounds.1,interfaceInv_lt_criticalShift]
  have he : reserve c ≤ 1/3 := by
    have hr := reserve_antitone hc
    rw [reserve_criticalShift] at hr
    linarith [criticalReserve_lt_half_interface,interfaceLevel_bounds.2]
  have hneg : LoserNonpos (noSaleAction c (reserve c)) :=
    fun _ hφ _ hm => noSale_loser_nonpos hc₀ hφ hm
  exact ⟨⟨⟨_,h₁,hneg,fun _ _ h => noSale_support_first (reserve_pos c).le he hz h⟩⟩,
    ⟨⟨_,h₂,hneg,fun _ _ h => noSale_support_second (reserve_pos c).le he hz h⟩⟩⟩

end
end ShiftedAuction.Boundary
