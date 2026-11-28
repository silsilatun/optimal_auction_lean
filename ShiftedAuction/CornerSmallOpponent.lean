import ShiftedAuction.CornerLowExterior
import ShiftedAuction.CornerLoserBalance
import Mathlib.Tactic

/-! A low winner above reserve and below the interface. -/
namespace ShiftedAuction.Boundary
noncomputable section
open Set MeasureTheory Menu Sale

private theorem unequal_winners {e : ℝ} {y z : Bid} (hz : total z ≤ 1/3)
    (hy : total z < total y) (he : e < total y) :
    winner (some e) (y,z)=some bundle₁ ∧ winner (some e) (z,y)=some bundle₂ := by
  obtain ⟨h₁,h₂⟩ := lowOpponent_winners hz le_rfl hy
  have lb₁ : total y ≤ soldMax (y,z) := soldScore_le (y,z) bundle₁
  have lb₂ : total y ≤ soldMax (z,y) := soldScore_le (z,y) bundle₂
  simpa only [winner,if_neg (not_le.mpr (hy.trans_le lb₁)),if_neg (not_le.mpr (hy.trans_le lb₂)),
    if_neg (not_le.mpr (he.trans_le lb₁)),if_neg (not_le.mpr (he.trans_le lb₂))] using And.intro h₁ h₂

private def smallVector (c : ℝ) (z : Bid) (q : ℝ × ℝ) :=
  if q.1+q.2 ≤ total z then cornerField interfaceLevel (reserve c) (total z) z.1 (q.1+q.2)
  else if q.1+q.2 ≤ interfaceLevel then cornerField interfaceLevel (reserve c) (q.1+q.2) q.1 (total z)
  else OuterField.field outerWeight q (bidPoint z)

private theorem small_weights {c : ℝ} {z : Bid} (hr : reserve c < total z)
    (hs : total z < interfaceLevel) {y : Bid} (hne : total y ≠ total z) :
    let w := saleWeights c (some (reserve c)) (reserveField c)
    unshift c (w.first (y,z)) = smallVector c z (bidPoint y) ∧
    unshift c (w.second (z,y)) = smallVector c z (bidPoint y) := by
  have hs3 : total z ≤ 1/3 := hs.le.trans (interfaceLevel_bounds.2.le.trans (by norm_num))
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨h₂,h₁⟩ := unequal_winners (h.le.trans hs3) h hr
    have eqv : smallVector c z (bidPoint y) = reserveField c z y := by
      unfold smallVector
      rw [if_pos (show (bidPoint y).1+(bidPoint y).2 ≤ total z from h.le)]
      unfold reserveField
      rw [if_pos hs.le]
      rfl
    rw [eqv]
    simp only [saleWeights,h₁,h₂,outcomeWeights,unshift]
    change ((reserveField c z y).1+c-c,(reserveField c z y).2+c-c)=_ ∧
      ((reserveField c z y).1+c-c,(reserveField c z y).2+c-c)=_
    simp
  · obtain ⟨h₁,h₂⟩ := unequal_winners hs3 h (hr.trans h)
    have eqv : smallVector c z (bidPoint y) = reserveField c y z := by
      unfold smallVector
      rw [if_neg (not_le.mpr (show total z < (bidPoint y).1+(bidPoint y).2 from h))]
      rfl
    rw [eqv]
    simp only [saleWeights,h₁,h₂,outcomeWeights,unshift]
    change ((reserveField c y z).1+c-c,(reserveField c y z).2+c-c)=_ ∧
      ((reserveField c y z).1+c-c,(reserveField c y z).2+c-c)=_
    simp

theorem smallOpponent_slice_laws {c : ℝ} {z : Bid} (hr : reserve c < total z)
    (hs : total z < interfaceLevel) :
    let w := saleWeights c (some (reserve c)) (reserveField c)
    ∃ p ∈ Icc (reserve c) (total z), ∃ a b : ℝ,
      LoserNonpos (physicalLoserAction (total z) p a b) ∧
      HasSliceLaw (fun y => unshift c (w.first (y,z))) (physicalLoserAction (total z) p a b) ∧
      HasSliceLaw (fun y => unshift c (w.second (z,y))) (physicalLoserAction (total z) p a b) := by
  let s := total z
  let e := reserve c
  let Z := interfaceLevel
  have hZ : interfaceLevel ≤ 1/3 := interfaceLevel_bounds.2.le.trans (by norm_num)
  have hs₀ : 0 < s := (reserve_pos c).trans hr
  have hx : (z.1:ℝ) ≤ s := by change (z.1:ℝ) ≤ z.1+z.2; linarith [z.2.2.1]
  obtain ⟨p,hp,a,b,hlo,hhi,hneg⟩ := cornerLoserCertificate (reserve_pos c) hr.le hs hZ z.1.2.1 hx
  let K := fun t => cornerField Z e s z.1 t
  have core : HasSliceLaw (fun y => smallVector c z (bidPoint y)) (physicalLoserAction s p a b) := by
    intro v hv
    let G := fun q => fderiv ℝ v q (smallVector c z q)
    let T := fullBand 0 s
    let W := fullBand s Z
    let O := aboveLevel Z
    have mt : MeasurableSet T := measurableSet_levelCell measurable_const measurable_id
    have mw : MeasurableSet W := measurableSet_levelCell measurable_const measurable_id
    have mo : MeasurableSet O := (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    have loser := corner_loser_balance ((reserve_pos c).trans_le hp.1) hp.2 K hlo hhi hv
    have winner := cornerWinnerBalance (e := e) (z := s) (Z := Z)
      (by rw [max_eq_right hr.le]; exact hs₀) (by rw [max_eq_right hr.le]; exact hs) hZ hv
    dsimp only at winner
    rw [max_eq_right hr.le] at winner
    have outer := low_exterior_balance z.1.2.1 z.2.2.1 (show OuterField.sumValue (bidPoint z) ≤ 1/3 from hs.le.trans hZ) hv
    have ltg : G =ᵐ[volume.restrict T] (fun q => fderiv ℝ v q (K (q.1+q.2))) := by
      filter_upwards [ae_restrict_mem mt] with q hq
      simp only [G,smallVector,if_pos (show q.1+q.2 ≤ total z from hq.1.2),K,Z,e,s]
    have wtg : G =ᵐ[volume.restrict W] cornerPhysicalFlux Z e s v := by
      filter_upwards [ae_restrict_mem mw] with q hq
      simp only [G,smallVector,if_neg (not_le.mpr (show total z < q.1+q.2 from hq.1.1)),
        if_pos (show q.1+q.2 ≤ interfaceLevel from hq.1.2)]
      let k := cornerField Z e (q.1+q.2) q.1 s
      change fderiv ℝ v q k = k.1*partialX v q+k.2*partialY v q
      have linear (a b : ℝ) : fderiv ℝ v q (a,b) = a*partialX v q+b*partialY v q := by
        change fderiv ℝ v q (a,b)=a*fderiv ℝ v q (1,0)+b*fderiv ℝ v q (0,1)
        rw [show (a,b)=a • ((1,0):ℝ × ℝ)+b • ((0,1):ℝ × ℝ) by ext <;> simp,map_add,map_smul,
          map_smul,smul_eq_mul,smul_eq_mul]
      exact linear k.1 k.2
    have otg : G =ᵐ[volume.restrict O] (fun q => fderiv ℝ v q (OuterField.field outerWeight q (bidPoint z))) := by
      filter_upwards [ae_restrict_mem mo] with q hq
      have hqZ : interfaceLevel < q.1+q.2 := hq.2
      simp only [G,smallVector,if_neg (not_le.mpr (hs.trans hqZ)),if_neg (not_le.mpr hqZ)]
    have hZ₁ : Z ≤ 1 := hZ.trans (by norm_num)
    have joins := exterior_join hs.le hZ₁ (winner.1.congr_fun_ae wtg.symm) (outer.1.congr_fun_ae otg.symm)
    have joinz := exterior_join hs₀.le (hs.le.trans hZ₁) (loser.1.congr_fun_ae ltg.symm) joins.1
    have cover : bidSquare =ᵐ[volume] aboveLevel 0 := by
      filter_upwards [ae_off_level_graph (f := fun _ => (0:ℝ)) measurable_const] with q hq
      apply propext
      exact ⟨fun h => ⟨h,by
        have hpos := lt_of_le_of_ne h.1.1 hq.symm
        change 0 < q.1+q.2
        linarith [h.2.1]⟩,fun h => h.1⟩
    have splitG := bidSquare_split_levels hs₀.le hs.le hZ₁ (joinz.1.congr_set_ae cover)
    have splitV := bidSquare_split_levels hs₀.le hs.le hZ₁
      (hv.continuous.continuousOn.integrableOn_compact
        (show IsCompact bidSquare from isCompact_Icc.prod isCompact_Icc) (μ := volume))
    change (∫ q in bidSquare,G q) = (∫ q in T,G q)+(∫ q in W,G q)+∫ q in O,G q at splitG
    rw [integral_congr_ae ltg,integral_congr_ae wtg,integral_congr_ae otg] at splitG
    dsimp only at loser outer
    unfold squareFunctional
    change _=(∫ y : Bid,G (bidPoint y))+physicalLoserAction s p a b v
    rw [bid_integral_square v,bid_integral_square G,splitG,splitV]
    have hL := loser.2
    have hW := winner.2
    have hO := outer.2
    dsimp only [T,W,O,fullBand,Z,s,e] at hL hW hO ⊢
    linarith only [hL,hW,hO]
  have hd : ∀ᵐ y : Bid ∂volume,total y ≠ total z := by
    have hp' := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
    let μ : Measure ℝ := volume.restrict (Icc 0 1)
    have hμ : μ.prod μ ≤ (volume : Measure (ℝ × ℝ)) :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    exact hp'.quasiMeasurePreserving.tendsto_ae.eventually
      ((ae_off_total (total z)).filter_mono (ae_mono hμ))
  refine ⟨p,hp,a,b,hneg,?_,?_⟩
  · intro v hv
    rw [core v hv]
    congr 1
    apply integral_congr_ae
    filter_upwards [hd] with y hy
    rw [(small_weights hr hs hy).1]
  · intro v hv
    rw [core v hv]
    congr 1
    apply integral_congr_ae
    filter_upwards [hd] with y hy
    rw [(small_weights hr hs hy).2]

theorem physicalLoserAction_support {s p a b : ℝ} (hp : 0 < p) (hps : p ≤ s)
    {v : ℝ × ℝ → ℝ} (hv : Continuous v)
    (zero : ∀ x y : ℝ,0 ≤ x → 0 ≤ y → x+y ≤ s → v (x,y)=0) :
    physicalLoserAction s p a b v = 0 := by
  have hs := hp.le.trans hps
  have avg {t : ℝ} (h : t ∈ Icc 0 s) : levelAverage v t=0 := by
    unfold levelAverage
    calc
      _ = ∫ _ in (0:ℝ)..1,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le zero_le_one] at hr
        exact zero _ _ (mul_nonneg hr.1 h.1) (mul_nonneg (sub_nonneg.mpr hr.2) h.1)
          (by linarith only [show r*t+(1-r)*t=t by ring,h.2])
      _ = 0 := by simp
  have axis {t : ℝ} (h : t ∈ Icc 0 s) : v (0,t)=0 ∧ v (t,0)=0 :=
    ⟨zero _ _ le_rfl h.1 (by simpa using h.2),zero _ _ h.1 le_rfl (by simpa using h.2)⟩
  have hlow : (∫ t in (0:ℝ)..p,a*v (0,t)+b*v (t,0)-3*t*levelAverage v t)=0 := by
    calc
      _ = ∫ _ in (0:ℝ)..p,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hp.le] at ht
        have h : t ∈ Icc 0 s := ⟨ht.1,ht.2.trans hps⟩
        simp [(axis h).1,(axis h).2,avg h]
      _ = 0 := by simp
  have hhigh : (∫ t in p..s,center s t*(v (t,0)+v (0,t))+density t*levelAverage v t)=0 := by
    calc
      _ = ∫ _ in p..s,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hps] at ht
        have h : t ∈ Icc 0 s := ⟨hp.le.trans ht.1,ht.2⟩
        simp [(axis h).1,(axis h).2,avg h]
      _ = 0 := by simp
  rw [physicalLoserAction_eq hp hps a b hv,cornerLoserAction,hlow,hhigh,avg ⟨hp.le,hps⟩,
    zero 0 0 le_rfl le_rfl (by simpa using hs)]
  ring

theorem smallOpponent_certificates {c : ℝ} {z : Bid} (hr : reserve c < total z)
    (hs : total z < interfaceLevel) :
    let w := saleWeights c (some (reserve c)) (reserveField c)
    Nonempty (SliceCertificate c (fun y => w.first (y,z))
      ((candidate c (some (reserve c))).slice₁ (candidate_feasible c _) z)) ∧
    Nonempty (SliceCertificate c (fun y => w.second (z,y))
      ((candidate c (some (reserve c))).slice₂ (candidate_feasible c _) z)) := by
  obtain ⟨p,hp,a,b,neg,law₁,law₂⟩ := smallOpponent_slice_laws hr hs
  have hthird : total z ≤ 1/3 := hs.le.trans (interfaceLevel_bounds.2.le.trans (by norm_num))
  have lift {v : ℝ × ℝ → ℝ} (hv : Continuous v)
      (hzero : ∀ y ∈ loserPolygon z,v (bidPoint y)=0) : physicalLoserAction (total z) p a b v = 0 := by
    apply physicalLoserAction_support ((reserve_pos c).trans_le hp.1) hp.2 hv
    intro x y hx hy hsum
    let a' : Coordinate := ⟨x,hx,by linarith⟩
    let b' : Coordinate := ⟨y,hy,by linarith⟩
    have inside : (a',b') ∈ loserPolygon z :=
      ⟨hsum,by change x ≤ z.1+1/3; linarith [z.1.2.1],by change y ≤ z.2+1/3; linarith [z.2.2.1]⟩
    exact hzero _ inside
  refine ⟨⟨⟨_,law₁,neg,?_⟩⟩,⟨⟨_,law₂,neg,?_⟩⟩⟩
  · intro φ hφ hzer
    exact lift hφ (fun y hy => hzer y (candidate_zero_on_loser c (some (reserve c)) hy).1)
  · intro φ hφ hzer
    exact lift hφ (fun y hy => hzer y (candidate_zero_on_loser c (some (reserve c)) hy).2)

/-- Pointwise coverage of both bidder slices for every fixed opponent
whose total lies strictly below the interface. -/
theorem belowInterface_certificates {c : ℝ} {z : Bid} (hc : criticalShift ≤ c)
    (hs : total z < interfaceLevel) :
    let w := saleWeights c (some (reserve c)) (reserveField c)
    Nonempty (SliceCertificate c (fun y => w.first (y,z))
      ((candidate c (some (reserve c))).slice₁ (candidate_feasible c _) z)) ∧
    Nonempty (SliceCertificate c (fun y => w.second (z,y))
      ((candidate c (some (reserve c))).slice₂ (candidate_feasible c _) z)) := by
  rcases le_or_gt (total z) (reserve c) with h|h
  · have laws := lowOpponent_actual_slice_laws hc h
    exact lowOpponent_certificates_of_law hc h laws.1 laws.2
  · exact smallOpponent_certificates h hs

end
end ShiftedAuction.Boundary
