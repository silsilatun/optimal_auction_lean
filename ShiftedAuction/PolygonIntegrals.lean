import ShiftedAuction.PolygonResidual
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Area integrability on the fixed loser polygon and integrability of its
two horizontal traces imply integrability of every continuously weighted
row action, including the row mass. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory

theorem polygon_inner_integrable {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (polygon a b s)) :
    IntervalIntegrable (fun t => ∫ x in (0:ℝ)..min a (s-t), f (x,t)) volume 0 (min b s) := by
  classical
  let K := (polygon a b s).indicator f
  have hK : Integrable K := (integrable_indicator_iff (measurableSet_polygon a b s)).2 hf
  rw [Measure.volume_eq_prod] at hK
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_min hb hs)).2
  apply hK.integral_prod_right.integrableOn.congr_fun _ measurableSet_Ioc
  intro t ht
  have hstop : 0 ≤ min a (s-t) := le_min ha (sub_nonneg.mpr (ht.2.trans (min_le_right ..)))
  change (∫ x : ℝ, K (x,t)) = ∫ x in (0:ℝ)..min a (s-t), f (x,t)
  rw [intervalIntegral.integral_of_le hstop,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc 0 (min a (s-t))
  · exact (indicator_of_mem (s:=polygon a b s) ⟨ht,hx⟩ f).trans
      (indicator_of_mem hx (fun x => f (x,t))).symm
  · have hxn : (x,t) ∉ polygon a b s := fun hn => hx hn.2
    simp [K,indicator_of_notMem hxn,indicator_of_notMem hx]

theorem polygon_integrable_mul {h : ℝ × ℝ} {d φ : ℝ × ℝ → ℝ}
    (hd : IntegrableOn d (losingPolygon h)) (hc : Continuous φ) :
    IntegrableOn (fun q => d q*φ q) (losingPolygon h) := by
  apply hd.mul_continuousOn_of_subset (K:=Icc ((0:ℝ),(0:ℝ)) (1,1)) hc.continuousOn
    (measurableSet_polygon ..) isCompact_Icc
  rintro ⟨x,t⟩ hq
  obtain ⟨hx,hx',ht,ht',_⟩ := polygon_mem.mp hq
  exact ⟨⟨hx.le,ht.le⟩,⟨hx'.trans (min_le_left ..),ht'.trans (min_le_left ..)⟩⟩

theorem planar_integrabilities {h : ℝ × ℝ} {S : ℝ × ℝ → ℝ × ℝ} {d φ : ℝ × ℝ → ℝ}
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2) (hc : Continuous φ)
    (hA : IntegrableOn d (losingPolygon h))
    (hL : IntervalIntegrable (fieldRows h S d).left volume 0 (fieldRows h S d).top)
    (hE : IntervalIntegrable (fieldRows h S d).edge volume 0 (fieldRows h S d).top) :
    let R := fieldRows h S d
    IntervalIntegrable (R.boundary φ) volume 0 R.top ∧ IntervalIntegrable (R.weightedIntegral φ) volume 0 R.top ∧
      IntegrableOn (fun q => d q*φ q) (losingPolygon h) := by
  have hW := polygon_integrable_mul hA hc
  have hI := polygon_inner_integrable (a:=min 1 (h.1+1/3)) (b:=min 1 (h.2+1/3)) (s:=h.1+h.2)
    (le_min zero_le_one (by linarith)) (le_min zero_le_one (by linarith)) (add_nonneg h₁ h₂) hW
  have hstop : Continuous (rowEnd h.1 (h.1+h.2)) := by unfold rowEnd; fun_prop
  have hleft : Continuous (fun t => φ (0,t)) := hc.comp (continuous_const.prodMk continuous_id)
  have hedge : Continuous (fun t => φ ((fieldRows h S d).stop t,t)) := hc.comp (hstop.prodMk continuous_id)
  exact ⟨(hL.mul_continuousOn hleft.continuousOn).sub (hE.mul_continuousOn hedge.continuousOn),hI,hW⟩

theorem fieldRows_test_integrable {h : ℝ × ℝ} {S : ℝ × ℝ → ℝ × ℝ} {d φ : ℝ × ℝ → ℝ}
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2) (hc : Continuous φ)
    (hA : IntegrableOn d (losingPolygon h))
    (hL : IntervalIntegrable (fieldRows h S d).left volume 0 (fieldRows h S d).top)
    (hE : IntervalIntegrable (fieldRows h S d).edge volume 0 (fieldRows h S d).top) :
    IntervalIntegrable ((fieldRows h S d).test φ) volume 0 (fieldRows h S d).top := by
  have H := planar_integrabilities h₁ h₂ hc hA hL hE
  exact H.1.sub H.2.1

theorem fieldRows_valid {h : ℝ × ℝ} {S : ℝ × ℝ → ℝ × ℝ} {d : ℝ × ℝ → ℝ}
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2)
    (hA : IntegrableOn d (losingPolygon h))
    (hL : IntervalIntegrable (fieldRows h S d).left volume 0 (fieldRows h S d).top)
    (hE : IntervalIntegrable (fieldRows h S d).edge volume 0 (fieldRows h S d).top)
    (hRow : let R := fieldRows h S d
      ∀ t ∈ Icc 0 R.top, 0 ≤ R.stop t ∧ 0 ≤ R.edge t ∧ 0 ≤ R.mass t ∧
      IntervalIntegrable (R.density t) volume 0 (R.stop t) ∧
      0 ≤ᵐ[volume.restrict (Ioc 0 (R.stop t))] R.density t) : (fieldRows h S d).Valid := by
  let R := fieldRows h S d
  have htest {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) := fieldRows_test_integrable h₁ h₂ hc hA hL hE
  refine ⟨le_min (le_min zero_le_one (by linarith)) (add_nonneg h₁ h₂),?_,?_,fun _ hc => htest hc⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hRow t ⟨ht.1.le,ht.2⟩
  · have H := htest (continuous_const (y:=(1:ℝ)))
    have he : R.test (fun _ => 1) = -R.mass := funext R.test_const_one
    change IntervalIntegrable (R.test (fun _ => 1)) volume 0 R.top at H
    rw [he] at H
    simpa only [neg_neg] using H.neg

theorem integrableOn_losing_swap {h : ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn (fun q => f q.swap) (losingPolygon h.swap)) : IntegrableOn f (losingPolygon h) := by
  classical
  let K := (losingPolygon h.swap).indicator (fun q => f q.swap)
  have hm (u : ℝ × ℝ) : MeasurableSet (losingPolygon u) := measurableSet_polygon ..
  have hK : Integrable K := (integrable_indicator_iff (hm h.swap)).2 hf
  have he : (losingPolygon h).indicator f = fun q => K q.swap := by
    funext q
    have eqv : q.swap ∈ losingPolygon h.swap ↔ q ∈ losingPolygon h := by
      unfold losingPolygon
      simp only [Prod.fst_swap,Prod.snd_swap,add_comm h.2 h.1]
      exact polygon_swap q
    by_cases hq : q ∈ losingPolygon h
    · simp only [K,indicator_of_mem hq,indicator_of_mem (eqv.2 hq),Prod.swap_swap]
    · simp only [K,indicator_of_notMem hq,indicator_of_notMem (mt eqv.1 hq)]
  apply (integrable_indicator_iff (hm h)).1
  rw [he,Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hK
  exact hK.swap

end
end ShiftedAuction.Rows
