import ShiftedAuction.OuterEdges
import ShiftedAuction.WinnerBands

namespace ShiftedAuction.Menu
noncomputable section
open Set MeasureTheory

private theorem integrated_cut {c t : ℝ} (hc : c ∈ Icc 0 1) (ht : t ≤ 2)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ s in t..2, if s ≤ 1+c then -(3*c/2)*f (s-c) else g (s-1)) =
      (∫ y in max c (t-1)..1,g y) - (3*c/2)*(∫ y in min 1 (t-c)..1,f y) := by
  let F (s : ℝ) := if s ≤ 1+c then -(3*c/2)*f (s-c) else g (s-1)
  have hc₂ : 1+c ≤ 2 := by linarith [hc.2]
  have high (r : ℝ) (hr : 1+c ≤ r) (hr' : r ≤ 2) :
      F =ᵐ[volume.restrict (uIoc r 2)] fun s => g (s-1) := by
    rw [uIoc_of_le hr']
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=r) (b:=(2:ℝ)))] with s hs
    exact if_neg (not_le.mpr (hr.trans_lt hs.1))
  have ig : Continuous (fun s => g (s-1)) := by fun_prop
  change (∫ s in t..2,F s) = _
  by_cases h : t ≤ 1+c
  · have low : F =ᵐ[volume.restrict (uIoc t (1+c))] fun s => -(3*c/2)*f (s-c) := by
      rw [uIoc_of_le h]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=t) (b:=1+c))] with s hs
      exact if_pos hs.2
    have i : Continuous (fun s => -(3*c/2)*f (s-c)) := by fun_prop
    have hi := high (1+c) le_rfl hc₂
    rw [← intervalIntegral.integral_add_adjacent_intervals ((i.intervalIntegrable ..).congr_ae low.symm)
      ((ig.intervalIntegrable ..).congr_ae hi.symm),intervalIntegral.integral_congr_ae_restrict low,
      intervalIntegral.integral_congr_ae_restrict hi,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_sub_right,
      max_eq_left (by linarith),min_eq_right (by linarith)]
    simp only [show 1+c-c=1 by ring,show 1+c-1=c by ring,show (2:ℝ)-1=1 by norm_num]
    ring
  · rw [intervalIntegral.integral_congr_ae_restrict (high t (le_of_not_ge h) ht),
      intervalIntegral.integral_comp_sub_right,max_eq_right (by linarith),min_eq_left (by linarith)]
    norm_num

def winnerVertical (v : ℝ × ℝ → ℝ) (a b : ℝ) :=
  lineTest v 1 (tieStart b a) 1 - 3*faceLower a/2*lineTest v (faceLower a) (tieEnd b a) 1

theorem winner_side_integral (z : Bid) {v : ℝ × ℝ → ℝ} (hv : Continuous v) :
    (∫ s in total z..2,winnerSide z v s) =
      winnerVertical v z.1 z.2+winnerVertical (fun q => v q.swap) z.2 z.1 := by
  let a : ℝ := z.1
  let b : ℝ := z.2
  have ha := face_intervals z.1.property z.2.property
  have hb := face_intervals z.2.property z.1.property
  have ht : total z ≤ 2 := by dsimp [total]; linarith [z.1.property.2,z.2.property.2]
  let G (s : ℝ) := if s ≤ 1+faceLower b then -(3*faceLower b/2)*v (s-faceLower b,faceLower b) else v (1,s-1)
  let H (s : ℝ) := if s ≤ 1+faceLower a then -(3*faceLower a/2)*v (faceLower a,s-faceLower a) else v (s-1,1)
  have eqn : winnerSide z v = fun s => G s+H s := by
    funext s
    by_cases hb' : s ≤ 1+max 0 ((z.2:ℝ)-1/3) <;>
      by_cases ha' : s ≤ 1+max 0 ((z.1:ℝ)-1/3) <;>
      simp [winnerSide,G,H,a,b,faceLower,hb',ha',sub_eq_add_neg] <;> split <;> simp_all
  have piece (k : ℝ) {f g : ℝ → ℝ} (h₁ : Continuous f) (h₂ : Continuous g) :
      IntervalIntegrable (fun s => if s ≤ k then f s else g s) volume (total z) 2 := by
    apply intervalIntegrable_iff.mpr
    exact Integrable.piecewise (s := Iic k) measurableSet_Iic.nullMeasurableSet
      (intervalIntegrable_iff.mp (h₁.intervalIntegrable ..)).integrableOn
      (intervalIntegrable_iff.mp (h₂.intervalIntegrable ..)).integrableOn
  have ig : IntervalIntegrable G volume (total z) 2 := piece _ (by fun_prop) (by fun_prop)
  have ih : IntervalIntegrable H volume (total z) 2 := piece _ (by fun_prop) (by fun_prop)
  have eG := integrated_cut (c := faceLower b) (f := fun y => v (y,faceLower b))
    (g := fun y => v (1,y)) hb.1 ht (by fun_prop) (by fun_prop)
  have eH := integrated_cut (c := faceLower a) (f := fun y => v (faceLower a,y))
    (g := fun y => v (y,1)) ha.1 ht (by fun_prop) (by fun_prop)
  rw [eqn,intervalIntegral.integral_add ig ih,eG,eH]
  dsimp only [winnerVertical,lineTest,Prod.swap,total,a,b] at *
  rw [ha.2.2.2.2.2.1,ha.2.2.2.2.2.2,hb.2.2.2.2.2.1,hb.2.2.2.2.2.2,
    add_comm (z.2:ℝ) (z.1:ℝ)]
  ring

end
end ShiftedAuction.Menu
