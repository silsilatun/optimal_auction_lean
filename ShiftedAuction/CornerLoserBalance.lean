module
public import ShiftedAuction.CornerGluing
public import ShiftedAuction.CornerStreamRegular
import Mathlib.Tactic

/-! The signed physical loser integral for a winner below the interface. -/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

private theorem full_cell_flux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {k j d : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hj : ContDiff ℝ 1 j) (hd : Continuous d)
    (hder : ∀ r, HasDerivAt (fun t => k t+j t) (d r) r)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    let W := levelCell a b (fun _ => 0) id
    IntegrableOn (physicalFlux v k j) W ∧
    (∫ q in W,physicalFlux v k j q) =
      (k b+j b)*(∫ x in (0:ℝ)..b,v (x,b-x))-(k a+j a)*(∫ x in (0:ℝ)..a,v (x,a-x))-
      (∫ r in a..b,k r*v (0,r)+j r*v (r,0))-∫ q in W,d (q.1+q.2)*v q := by
  have sub := levelCell_subset_square (a := a) (b := b) (lo := fun _ => 0) (hi := id)
    (fun _ _ => ⟨le_rfl,le_rfl⟩)
  have compactSq : IsCompact (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) := isCompact_Icc.prod isCompact_Icc
  refine ⟨(physicalFlux_integrable_compact hv hk.continuous hj.continuous compactSq).mono_set sub,?_⟩
  have h := cell_flux_boundary_density hv hab (lo := fun _ => 0) (hi := id) contDiff_const contDiff_id
    hk hj hd hder (fun _ hs => ha.trans hs.1.le) compactSq sub
  have hedge (r : ℝ) :
      cellGraphEdge v id k j r-cellGraphEdge v (fun _ => 0) k j r = -(k r*v (0,r)+j r*v (r,0)) := by
    simp [cellGraphEdge]
    <;> ring
  simp_rw [hedge] at h
  simp only [cellLevelEdge_eq,id_eq,intervalIntegral.integral_neg] at h
  linarith only [h]

private theorem fderiv_coord (v : ℝ × ℝ → ℝ) (q k : ℝ × ℝ) :
    fderiv ℝ v q k=k.1*partialX v q+k.2*partialY v q := by
  obtain ⟨x,y⟩ := k
  change fderiv ℝ v q (x,y) = x*fderiv ℝ v q (1,0)+y*fderiv ℝ v q (0,1)
  rw [show (x,y)=x • ((1,0):ℝ × ℝ)+y • ((0,1):ℝ × ℝ) by ext <;> simp,map_add,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul]

theorem corner_loser_balance {s p a b : ℝ} (hp : 0 < p) (hps : p ≤ s)
    (K : ℝ → ℝ × ℝ) (hlo : ∀ z ∈ Ioo 0 p,K z=(a,b))
    (hhi : ∀ z ∈ Ioo p s,K z=(center s z,center s z))
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    let W := levelCell 0 s (fun _ => 0) id
    let F := fun q : ℝ × ℝ => fderiv ℝ v q (K (q.1+q.2))
    IntegrableOn F W ∧ (∫ q in W,F q)+physicalLoserAction s p a b v =
      v (0,0)+levelTrace s*(∫ x in (0:ℝ)..s,v (x,s-x))-3*∫ q in W,v q := by
  let T := levelCell 0 p (fun _ => 0) id
  let U := levelCell p s (fun _ => 0) id
  let W := levelCell 0 s (fun _ => 0) id
  let F := fun q : ℝ × ℝ => fderiv ℝ v q (K (q.1+q.2))
  let k := fun r => center s (positiveLevel (p/2) r)
  have ha : 0 < p/2 := by linarith
  have hk : ContDiff ℝ 2 k := by
    have hh := contDiff_positiveLevel (p/2)
    unfold k center
    fun_prop (disch := intro x; exact mul_ne_zero (by norm_num) (positiveLevel_pos ha x).ne')
  have k_eq {r : ℝ} (h : p ≤ r) : k r=center s r := by
    simp [k,positiveLevel_eq ha (show p/2 ≤ r by linarith)]
  have d_eq {r : ℝ} (h : p ≤ r) : deriv k r=deriv (center s) r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds (show p/2 < r by linarith)] with x hx
    simp [k,positiveLevel_eq ha hx.le]
  have small := full_cell_flux (a := 0) (b := p) le_rfl hp.le
    (k := fun _ => a) (j := fun _ => b) (d := fun _ => 0) contDiff_const contDiff_const
    continuous_const (fun r => hasDerivAt_const r (a+b)) hv
  have big := full_cell_flux hp.le hps (k := k) (j := k) (d := fun r => 2*deriv k r)
    (hk.of_le (by decide)) (hk.of_le (by decide))
    (continuous_const.mul (hk.continuous_deriv (by decide)))
    (fun r => by
      have h := (hk.differentiable (by decide) r).hasDerivAt
      convert h.add h using 1 <;> ring) hv
  have mt : MeasurableSet T := measurableSet_levelCell measurable_const measurable_id
  have mu : MeasurableSet U := measurableSet_levelCell measurable_const measurable_id
  have e1 : F =ᵐ[volume.restrict T] physicalFlux v (fun _ => a) (fun _ => b) := by
    filter_upwards [ae_restrict_mem mt,ae_restrict_of_ae (ae_off_total p)] with q hq hn
    simp only [F,hlo _ ⟨hq.1.1,lt_of_le_of_ne hq.1.2 hn⟩,fderiv_coord,physicalFlux]
  have e2 : F =ᵐ[volume.restrict U] physicalFlux v k k := by
    filter_upwards [ae_restrict_mem mu,ae_restrict_of_ae (ae_off_total s)] with q hq hn
    simp only [F,hhi _ ⟨hq.1.1,lt_of_le_of_ne hq.1.2 hn⟩,fderiv_coord,physicalFlux,k_eq hq.1.1.le]
  have it := small.1.congr_fun_ae e1.symm
  have iu := big.1.congr_fun_ae e2.symm
  have cover : W=T ∪ U := by
    ext q
    change (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [← Ioc_union_Ioc_eq_Ioc hp.le hps,mem_union]
    tauto
  have disj : Disjoint T U := disjoint_left.mpr (fun _ ht hu => (not_lt.mpr ht.1.2) hu.1.1)
  change IntegrableOn F W ∧ _
  refine ⟨cover ▸ it.union iu,?_⟩
  have co : IsCompact (Icc (0:ℝ) s ×ˢ Icc (0:ℝ) s) := isCompact_Icc.prod isCompact_Icc
  have iw : IntegrableOn v W := (hv.continuous.continuousOn.integrableOn_compact co (μ := volume)).mono_set
    (levelCell_subset_square fun _ _ => ⟨le_rfl,le_rfl⟩)
  have ismall : IntegrableOn v T := iw.mono_set (cover ▸ subset_union_left)
  have ilarge : IntegrableOn v U := iw.mono_set (cover ▸ subset_union_right)
  have D : IntegrableOn (fun q : ℝ × ℝ => 2*deriv k (q.1+q.2)*v q) U := by
    have hh : Continuous (fun q : ℝ × ℝ => 2*deriv k (q.1+q.2)*v q) :=
      (continuous_const.mul ((hk.continuous_deriv (by decide)).comp (continuous_fst.add continuous_snd))).mul hv.continuous
    exact (hh.continuousOn.integrableOn_compact co (μ := volume)).mono_set
      (levelCell_subset_square fun _ _ => ⟨le_rfl,le_rfl⟩)
  have density : (∫ q in U,(2*deriv (center s) (q.1+q.2)-3)*v q) =
      (∫ q in U,2*deriv k (q.1+q.2)*v q)-3*∫ q in U,v q := by
    have iv : IntegrableOn (fun q => 3*v q) U := ilarge.const_mul 3
    rw [← integral_const_mul,← integral_sub D iv]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem mu] with q hq
    rw [d_eq hq.1.1.le]
    ring
  have axis : (∫ r in p..s,k r*v (0,r)+k r*v (r,0)) =
      ∫ r in p..s,center s r*(v (r,0)+v (0,r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hps] at hr
    change k r*v (0,r)+k r*v (r,0)=center s r*(v (r,0)+v (0,r))
    rw [k_eq hr.1]
    ring
  have trace : 2*center s s=levelTrace s := by
    unfold center levelTrace
    field_simp [(hp.trans_le hps).ne']
    ring
  have hT := small.2
  have hU := big.2
  simp only [intervalIntegral.integral_same,mul_zero,sub_zero,zero_mul,integral_zero] at hT
  rw [k_eq hps,k_eq le_rfl,axis] at hU
  change (∫ q in W,F q)+physicalLoserAction s p a b v = _-3*∫ q in W,v q
  rw [cover,setIntegral_union disj mu it iu,setIntegral_union disj mu ismall ilarge,
    integral_congr_ae e1,integral_congr_ae e2,hT,hU]
  unfold physicalLoserAction
  rw [density,integral_const_mul]
  linarith only [congrArg (fun d : ℝ => d*(∫ x in (0:ℝ)..s,v (x,s-x))) trace]

end
end
end ShiftedAuction.Boundary
