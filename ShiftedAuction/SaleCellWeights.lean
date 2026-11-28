import ShiftedAuction.SalePartition
import ShiftedAuction.SplitIntegrals
import ShiftedAuction.Fields

noncomputable section
namespace ShiftedAuction.Menu
open MeasureTheory Set Boundary Sale OuterField

def saleVector (z : Bid) (w : ℝ → ℝ) : Sale → ℝ × ℝ → Allocation
  | bundle₁ => fun q => field w q (bidPoint z)
  | bundle₂ => field w (bidPoint z)
  | split₁₂ => splitField (1,0)
  | split₂₁ => splitField (0,1)

private theorem unshift_outcome (c : ℝ) (S : Bid → Bid → Allocation) (y z : Bid) (a : Sale) :
    unshift c (outcomeWeights c S (y,z) (some a)).1 =
      match a with
      | bundle₁ => S y z
      | bundle₂ => S z y
      | split₁₂ => splitField (1,0) (bidPoint y)
      | split₂₁ => splitField (0,1) (bidPoint y) := by
  cases a <;> apply Prod.ext <;> change _+c-c=_ <;> rw [add_sub_cancel_right] <;> rfl

theorem mustSell_vector (z y : Bid) :
    unshift 0 ((saleWeights 0 none mustSellField).first (y,z)) =
    saleVector z tableWeight (soldWinner (y,z)) (bidPoint y) := by
  change unshift 0 (outcomeWeights 0 mustSellField (y,z) (some (soldWinner (y,z)))).1=_
  rw [unshift_outcome]
  cases soldWinner (y,z) <;> rfl

theorem reserve_vector {c : ℝ} (hc : criticalShift ≤ c) {z : Bid} (hz : interfaceLevel < total z) (y : Bid) :
    unshift c ((saleWeights c (some (reserve c)) (reserveField c)).first (y,z)) =
    saleVector z outerWeight (soldWinner (y,z)) (bidPoint y) := by
  have he := reserve_antitone hc
  rw [reserve_criticalShift] at he
  have hr : reserve c < total z := by linarith [criticalReserve_lt_half_interface,interfaceLevel_bounds.1]
  have hs : total z ≤ soldMax (y,z) := soldScore_le (y,z) bundle₂
  have ht : ¬ soldMax (y,z) ≤ reserve c := (hr.trans_le hs).not_ge
  simp only [saleWeights,winner,if_neg ht,unshift_outcome]
  cases h : soldWinner (y,z) with
  | bundle₁ =>
    have e := soldWinner_score (y,z)
    rw [h] at e
    have hy : ¬ total y ≤ interfaceLevel := (hz.trans_le (hs.trans_eq e.symm)).not_ge
    exact if_neg hy
  | bundle₂ | split₁₂ | split₂₁ =>
    first | exact if_neg hz.not_ge | rfl

theorem cell_gradient_integrable {z : Bid} {w : ℝ → ℝ} {V : Bid → Allocation}
    (hi : Integrable V volume) (he : ∀ y, V y = saleVector z w (soldWinner (y,z)) (bidPoint y))
    {v : ℝ × ℝ → ℝ} (hv : LipschitzWith 2 v) (a : Sale) :
    IntegrableOn (fun q => fderiv ℝ v q (saleVector z w a q)) (saleCell z a) := by
  let A := saleCell z a
  let F := fun q : ℝ × ℝ => fderiv ℝ v q (saleVector z w a q)
  have hP : Measurable bidPoint := by unfold bidPoint; fun_prop
  have hgrad : Integrable (fun y : Bid => fderiv ℝ v (bidPoint y) (V y)) volume := by
    have part (e : ℝ × ℝ) (j : Bid → ℝ) (hj : Integrable j volume) :
        Integrable (fun y => fderiv ℝ v (bidPoint y) e*j y) volume := by
      apply hj.bdd_mul ((measurable_fderiv_apply_const ℝ v e).comp hP).aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro y
      exact ((fderiv ℝ v (bidPoint y)).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hv) (norm_nonneg e))
    apply ((part (1,0) _ hi.fst).add (part (0,1) _ hi.snd)).congr
    apply Filter.Eventually.of_forall
    intro y
    let D := fderiv ℝ v (bidPoint y)
    change D (1,0)*(V y).1+D (0,1)*(V y).2=D (V y)
    calc
      _=D ((V y).1 • ((1,0):ℝ × ℝ)+(V y).2 • ((0,1):ℝ × ℝ)) := by
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring
      _=_ := by congr 1; ext <;> simp
  have hA := measurable_saleCell z a
  have hBid : Integrable ((A.indicator F) ∘ bidPoint) volume := by
    apply (hgrad.indicator (hA.preimage hP)).congr
    filter_upwards [ae_sale_cells z] with y hy
    by_cases hm : bidPoint y ∈ A
    · have ha := (hy a).2 hm
      simp [A,F,Set.indicator_of_mem hm,Set.indicator_of_mem (show y∈bidPoint ⁻¹' A from hm),he y,ha]
    · change (bidPoint ⁻¹' A).indicator _ y=A.indicator F (bidPoint y)
      rw [indicator_of_notMem (show y∉bidPoint ⁻¹' A from hm),indicator_of_notMem hm]
  have hp := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have emb := unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  have hQ := (hp.integrable_comp_emb emb).mp hBid
  rw [Measure.prod_restrict] at hQ
  have hfull : IntegrableOn (A.indicator F) bidSquare := hQ
  have hcell := hfull.mono_set (saleCell_subset z a)
  apply hcell.congr_fun_ae
  filter_upwards [ae_restrict_mem hA] with q hq
  exact indicator_of_mem hq _

theorem unshift_integrable {V : Bid → Allocation} (c : ℝ) (hi : Integrable V volume) :
    Integrable (fun y => unshift c (V y)) volume :=
  hi.sub (integrable_const ((c,c):Allocation))

end ShiftedAuction.Menu
