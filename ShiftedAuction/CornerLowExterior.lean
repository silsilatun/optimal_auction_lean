import ShiftedAuction.CornerOuterBands
import ShiftedAuction.CornerTopIntegral
import ShiftedAuction.CornerLowSlice
import ShiftedAuction.SquareRevenue
import Mathlib.Tactic

/-! The physical exterior boundary for a fixed opponent below reserve. -/
namespace ShiftedAuction.Boundary
noncomputable section
open Set MeasureTheory OuterField Menu
open scoped NNReal

private theorem exterior_cover {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    aboveLevel a =ᵐ[volume] (fullBand a b ∪ aboveLevel b) := by
  have sub : fullBand a b ⊆ bidSquare := (levelCell_subset_square (a := a) (b := b)
    (lo := fun _ => 0) (hi := id) (fun _ _ => ⟨le_rfl,le_rfl⟩)).trans
    (prod_mono (Icc_subset_Icc le_rfl hb) (Icc_subset_Icc le_rfl hb))
  filter_upwards [ae_off_level_graph (f := fun _ => (0:ℝ)) measurable_const] with q hx
  apply propext
  constructor
  · rintro ⟨hq,hs⟩
    by_cases h : b < q.1+q.2
    · exact Or.inr ⟨hq,h⟩
    · exact Or.inl ⟨⟨hs,le_of_not_gt h⟩,lt_of_le_of_ne hq.1.1 hx.symm,
          by change q.1 ≤ q.1+q.2; linarith [hq.2.1]⟩
  · rintro (hq|hq)
    · exact ⟨sub hq,hq.1.1⟩
    · exact ⟨hq.1,hab.trans_lt hq.2⟩

theorem exterior_join {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) {F : ℝ × ℝ → ℝ}
    (h1 : IntegrableOn F (fullBand a b)) (h2 : IntegrableOn F (aboveLevel b)) :
    IntegrableOn F (aboveLevel a) ∧
      (∫ q in aboveLevel a,F q) = (∫ q in fullBand a b,F q)+∫ q in aboveLevel b,F q := by
  have cover := exterior_cover hab hb
  have hm : MeasurableSet (aboveLevel b) := (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  have hd : Disjoint (fullBand a b) (aboveLevel b) :=
    disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hx.1.2) hy.2)
  exact ⟨(h1.union h2).congr_set_ae cover,(setIntegral_congr_set cover).trans (setIntegral_union hd hm h1 h2)⟩

theorem trace_interface (l : ℝ × ℝ) (hr : 1/3 ≤ rho l) (v : ℝ × ℝ → ℝ) :
    streamTrace (fun q => stream outerWeight q l) v interfaceLevel =
      levelTrace interfaceLevel*∫ x in (0:ℝ)..interfaceLevel,v (x,interfaceLevel-x) := by
  let Z := interfaceLevel
  have hZ : 0 < Z := lt_trans (by norm_num) interfaceLevel_bounds.1
  have hZ5 : Z ≤ 1/5 := (interfaceLevel_bounds.2.le).trans (by norm_num)
  have hw : outerWeight Z = 0 := by
    simp [Z,outerWeight,interfaceLevel_bounds.2,interfaceWeight_at_interface]
  have line (u : ℝ) : stream outerWeight (bandPoint (Z,u)) l = (1-Z)*(1-2*u)/2 := by
    simp only [bandPoint,cellPoint,id_eq,sub_zero,zero_add]
    change stream outerWeight (Z*u,Z-Z*u) l = _
    simp only [stream,if_neg (not_lt.mpr hr),sumValue,show Z*u+(Z-Z*u)=Z by ring,alpha,if_pos hZ5,hw,
      sub_zero,one_mul,zero_mul,add_zero,radial]
    field_simp [hZ.ne']
    ring
  have hd (u : ℝ) : deriv (fun t => stream outerWeight (bandPoint (Z,t)) l) u = -(1-Z) := by
    rw [funext line]
    have d := (((hasDerivAt_id u).const_mul 2).const_sub 1).const_mul (1-Z) |>.div_const 2
    exact (d.congr_deriv (show (1-Z)*(-(2*1))/2= -(1-Z) by ring)).deriv
  have norm (u : ℝ) : Z*(3*Z/2-1)+deriv (fun t => stream outerWeight (bandPoint (Z,t)) l) u =
      levelTrace Z*Z := by rw [hd]; unfold levelTrace; field_simp [hZ.ne']; ring
  change (∫ u in (0:ℝ)..1, (Z*(3*Z/2-1)+deriv (fun t => stream outerWeight (bandPoint (Z,t)) l) u)*
    v (bandPoint (Z,u))) = levelTrace Z*∫ x in (0:ℝ)..Z,v (x,Z-x)
  simp only [norm]
  rw [intervalIntegral.integral_const_mul,integral_level_line]
  have hav : (∫ u in (0:ℝ)..1,v (bandPoint (Z,u))) = levelAverage v Z := by
    unfold levelAverage
    apply intervalIntegral.integral_congr
    intro u _
    simp [bandPoint,cellPoint,mul_comm]
    <;> congr 2 <;> ring
  rw [hav]
  ring

theorem trace_one_low (w : ℝ → ℝ) {l : ℝ × ℝ} (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2)
    (hl : sumValue l ≤ 1/3) (v : ℝ × ℝ → ℝ) :
    streamTrace (fun q => stream w q l) v 1 =
      ∫ x in (0:ℝ)..1,lowTopLine l x*v (x,1-x) := by
  have hr : 1/3 ≤ rho l := by unfold rho; linarith
  have pzero (a : ℝ) (ha : a ≤ 1/3) : outerProfile (1-a) = 0 := by
    have hh : (1:ℝ)/3 < 1-a := by linarith
    simp only [outerProfile,if_neg (not_lt.mpr (show -(1:ℝ)/3 ≤ 1-a by linarith)),if_neg (not_le.mpr hh)]
  have hp := pzero l.1 (by unfold sumValue at hl; linarith)
  have hq := pzero l.2 (by unfold sumValue at hl; linarith)
  have line (x : ℝ) : stream w (bandPoint (1,x)) l =
      x*outerProfile (x-l.1)-(1-x)*outerProfile (1-x-l.2) := by
    simp only [bandPoint,cellPoint,id_eq,sub_zero,zero_add,one_mul]
    change stream w (x,1-x) l = _
    simp only [stream,if_neg (not_lt.mpr hr),sumValue,show x+(1-x)=1 by ring,alpha,
      if_neg (show ¬(1:ℝ) ≤ 1/5 by norm_num),if_pos le_rfl,strip,hp,hq,zero_mul,sub_zero,
      sub_self,zero_add,add_zero]
  unfold streamTrace
  rw [funext line]
  apply intervalIntegral.integral_congr
  intro u _
  have dP := (hasDerivAt_outerProfile (u-l.1)).comp u ((hasDerivAt_id u).sub_const l.1)
  have h₁ := (hasDerivAt_id u).const_sub 1
  have dQ := (hasDerivAt_outerProfile (1-u-l.2)).comp u (h₁.sub_const l.2)
  have d := ((hasDerivAt_id u).mul dP).sub (h₁.mul dQ)
  have du := d.deriv
  change deriv (fun x => x*outerProfile (x-l.1)-(1-x)*outerProfile (1-x-l.2)) u=_ at du
  dsimp only
  rw [du]
  have he : bandPoint (1,u)=(u,1-u) := by simp [bandPoint,cellPoint]
  rw [he]
  congr 1
  change _ = (3*u/2-1/2+outerProfile (u-l.1)+(1-u)*outerKappa (1-u-l.2))+
    (3*(1-u)/2-1/2+outerProfile (1-u-l.2)+(1-(1-u))*outerKappa (u-l.1))
  dsimp
  ring

theorem low_exterior_of_band {w : ℝ → ℝ} {a : ℝ} (ha : a ≤ 1)
    {l : ℝ × ℝ} (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2)
    (hl : sumValue l ≤ 1/3) {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v)
    (mid : BandBalance a 1 (fun q => fderiv ℝ v q (field w q l)) v
      (streamTrace (fun q => stream w q l) v)) :
    let F := fun q => fderiv ℝ v q (field w q l)
    IntegrableOn F (aboveLevel a) ∧
      (∫ q in aboveLevel a,F q) =
      (∫ b : Coordinate,v (1,b))+(∫ b : Coordinate,v (b,1))-
      streamTrace (fun q => stream w q l) v a-3*∫ q in aboveLevel a,v q := by
  have top := low_top_winner_balance w hl₁ hl₂ hl hv
  have flux := exterior_join ha le_rfl mid.fluxIntegrable top.1
  have area := exterior_join ha le_rfl mid.testIntegrable
    ((hv.continuous.continuousOn.integrableOn_compact
      (show IsCompact bidSquare from isCompact_Icc.prod isCompact_Icc) (μ := volume)).mono_set
        (show aboveLevel 1 ⊆ bidSquare from inter_subset_left))
  refine ⟨flux.1,?_⟩
  have coord (f : ℝ → ℝ) : (∫ t : Coordinate,f t) = ∫ t in (0:ℝ)..1,f t := by
    rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
  dsimp only
  rw [flux.2,mid.integral_eq,top.2,trace_one_low w hl₁ hl₂ hl,area.2,
    coord (fun x => v (1,x)),coord (fun x => v (x,1))]
  ring

/-- When the opponent has total at most one third, both split cells have
zero area. Its entire must-sell winner region is the portion of the
square above the opponent's total. -/
theorem mustSell_low_winner {l : ℝ × ℝ} (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2)
    (hpos : 0 < sumValue l) (hl : sumValue l ≤ 1/3) {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    let t := sumValue l
    let F := fun q => fderiv ℝ v q (field tableWeight q l)
    IntegrableOn F (aboveLevel t) ∧ (∫ q in aboveLevel t,F q) =
      (∫ b : Coordinate,v (1,b))+(∫ b : Coordinate,v (b,1))-
      streamTrace (fun q => stream tableWeight q l) v t-3*∫ q in aboveLevel t,v q := by
  have hr : 1/3 ≤ rho l := by unfold rho; linarith
  have h1 := hl.trans (show (1/3:ℝ) ≤ 1 by norm_num)
  exact low_exterior_of_band h1 hl₁ hl₂ hl hv (mustSell_outer_subband hr hpos h1 le_rfl hv)

theorem reserve_low_winner {l : ℝ × ℝ} (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2)
    (hpos : interfaceLevel ≤ sumValue l) (hl : sumValue l ≤ 1/3)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    let t := sumValue l
    let F := fun q => fderiv ℝ v q (field outerWeight q l)
    IntegrableOn F (aboveLevel t) ∧ (∫ q in aboveLevel t,F q) =
      (∫ b : Coordinate,v (1,b))+(∫ b : Coordinate,v (b,1))-
      streamTrace (fun q => stream outerWeight q l) v t-3*∫ q in aboveLevel t,v q := by
  have hr : 1/3 ≤ rho l := by unfold rho; linarith
  have h1 := hl.trans (show (1/3:ℝ) ≤ 1 by norm_num)
  exact low_exterior_of_band h1 hl₁ hl₂ hl hv (reserve_outer_subband hr hpos h1 le_rfl hv)

theorem low_exterior_balance {l : ℝ × ℝ} (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2)
    (hl : sumValue l ≤ 1/3) {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    let F := fun q => fderiv ℝ v q (field outerWeight q l)
    IntegrableOn F (aboveLevel interfaceLevel) ∧
      (∫ q in aboveLevel interfaceLevel,F q) =
      (∫ b : Coordinate,v (1,b))+(∫ a : Coordinate,v (a,1))-
      levelTrace interfaceLevel*(∫ x in (0:ℝ)..interfaceLevel,v (x,interfaceLevel-x))-
      3*∫ q in aboveLevel interfaceLevel,v q := by
  have hr : 1/3 ≤ rho l := by unfold rho; linarith
  have mid := lower_outer_balance hr hv
  have h1 : interfaceLevel ≤ 1 := interfaceLevel_bounds.2.le.trans (by norm_num)
  simpa only [trace_interface l hr] using low_exterior_of_band h1 hl₁ hl₂ hl hv mid

/-- Both bidder labels satisfy the distributional slice identity on the
full square for every fixed opponent below reserve, including equality. -/
theorem lowOpponent_actual_slice_laws {c : ℝ} {z : Bid} (hc : criticalShift ≤ c)
    (hz : total z ≤ reserve c) :
    let w := saleWeights c (some (reserve c)) (reserveField c)
    HasSliceLaw (fun y => unshift c (w.first (y,z))) (noSaleAction c (reserve c)) ∧
    HasSliceLaw (fun y => unshift c (w.second (z,y))) (noSaleAction c (reserve c)) := by
  have heZ : reserve c < interfaceLevel := by
    have h := reserve_antitone hc
    rw [reserve_criticalShift] at h
    linarith [criticalReserve_lt_half_interface,interfaceLevel_bounds.1]
  have hZ : interfaceLevel ≤ 1/3 := interfaceLevel_bounds.2.le.trans (by norm_num)
  have hz' : sumValue (bidPoint z) ≤ 1/3 := hz.trans (heZ.le.trans hZ)
  have he := reserve_pos c
  have hZ1 : interfaceLevel ≤ 1 := hZ.trans (by norm_num)
  apply lowOpponent_slice_laws hc hz
  · intro φ hφ
    let G := fun q => fderiv ℝ φ q (lowVector c z q)
    let e := reserve c
    let Z := interfaceLevel
    have mp (a b : ℝ) : MeasurableSet (fullBand a b) := measurableSet_levelCell measurable_const measurable_id
    have mO : MeasurableSet (aboveLevel Z) := (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    have linear (q k : ℝ × ℝ) : fderiv ℝ φ q k = k.1*partialX φ q+k.2*partialY φ q := by
      obtain ⟨x,y⟩ := k
      change fderiv ℝ φ q (x,y) = x*fderiv ℝ φ q (1,0)+y*fderiv ℝ φ q (0,1)
      rw [show (x,y)=x • ((1,0):ℝ × ℝ)+y • ((0,1):ℝ × ℝ) by ext <;> simp,map_add,map_smul,
        map_smul,smul_eq_mul,smul_eq_mul]
    have iT : IntegrableOn G (fullBand 0 e) := by
      have i := (physicalFlux_integrable_compact (k₁ := fun _ => -c) (k₂ := fun _ => -c)
        hφ continuous_const continuous_const
        (show IsCompact (Icc (0:ℝ) e ×ˢ Icc (0:ℝ) e) from isCompact_Icc.prod isCompact_Icc)).mono_set
          (levelCell_subset_square (a := 0) (b := e) (lo := fun _ => 0) (hi := id) (fun _ _ => ⟨le_rfl,le_rfl⟩))
      apply i.congr_fun_ae
      filter_upwards [ae_restrict_mem (mp 0 e)] with q hq
      simp only [G,lowVector,if_pos (show q.1+q.2 ≤ reserve c from hq.1.2),linear,physicalFlux]
    have iW : IntegrableOn G (fullBand e Z) := by
      have hmax : max e (total z)=e := max_eq_left hz
      have i := (cornerWinnerBalance
        (e := e) (z := total z) (Z := Z) (hmax.symm ▸ he) (hmax.symm ▸ heZ) hZ hφ).1
      rw [hmax] at i
      apply i.congr_fun_ae
      filter_upwards [ae_restrict_mem (mp e Z)] with q hq
      simp only [G,lowVector,if_neg (not_le.mpr (show reserve c < q.1+q.2 from hq.1.1)),
        if_pos (show q.1+q.2 ≤ interfaceLevel from hq.1.2),linear,cornerPhysicalFlux,Z,e]
    have iO : IntegrableOn G (aboveLevel Z) := by
      apply (low_exterior_balance z.1.2.1 z.2.2.1 hz' hφ).1.congr_fun_ae
      filter_upwards [ae_restrict_mem mO] with q hq
      have hqZ : interfaceLevel < q.1+q.2 := hq.2
      simp only [G,lowVector,if_neg (not_le.mpr (heZ.trans hqZ)),if_neg (not_le.mpr hqZ)]
    have i := (exterior_join he.le (heZ.le.trans hZ1) iT (exterior_join heZ.le hZ1 iW iO).1).1
    apply i.congr_set_ae
    filter_upwards [ae_off_level_graph (f := fun _ => (0:ℝ)) measurable_const] with q hq
    apply propext
    constructor
    · intro h
      have hpos := lt_of_le_of_ne h.1.1 hq.symm
      exact ⟨h,by change 0 < q.1+q.2; linarith [h.2.1]⟩
    · exact fun h => h.1
  · intro φ hφ
    exact (low_exterior_balance z.1.2.1 z.2.2.1 hz' hφ).2

end
end ShiftedAuction.Boundary
