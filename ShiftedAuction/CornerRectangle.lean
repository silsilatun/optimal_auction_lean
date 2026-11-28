module

public import ShiftedAuction.CornerWinner
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Integration by parts for a locally Lipschitz test on a rectangle

The following lemmas justify Fubini for the two coordinate derivatives.
The derivatives need not extend continuously to the boundary.
-/

namespace ShiftedAuction.Boundary

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

theorem sliceAC {v : ℝ × ℝ → ℝ} (hv : LocallyLipschitz v) (x a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun y => v (x,y)) a b := by
  have h := hv.comp (LocallyLipschitz.prodMk_left x (β := ℝ))
  obtain ⟨_,hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := a) (b := b)) h.locallyLipschitzOn
  exact hk.absolutelyContinuousOnInterval

theorem weightedPartial_integrable {v P : ℝ × ℝ → ℝ}
    (hv : LocallyLipschitz v) (hP : Continuous P) (a b c d : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => P q * deriv (fun r => v (q.1,r)) q.2)
      (Icc a b ×ˢ Icc c d) := by
  let outer := Icc a b ×ˢ Icc (c-1) (d+1)
  have hcompact : IsCompact outer := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact
    hv.locallyLipschitzOn
  have hb (q : ℝ × ℝ) (hq : q ∈ Icc a b ×ˢ Icc c d) :
      ‖deriv (fun r => v (q.1,r)) q.2‖ ≤ (K : ℝ) := by
    have hmap : MapsTo (Prod.mk q.1) (Icc (c-1) (d+1)) outer :=
      fun _ hr => ⟨hq.1, hr⟩
    have hlocal : LipschitzOnWith K (fun r => v (q.1,r)) (Icc (c-1) (d+1)) := by
      simpa only [mul_one, Function.comp_def] using
        hK.comp (LipschitzWith.prodMk_left q.1).lipschitzOnWith hmap
    apply norm_deriv_le_of_lipschitzOn _ hlocal
    exact Icc_mem_nhds (by linarith [hq.2.1]) (by linarith [hq.2.2])
  have hm : Measurable (fun q : ℝ × ℝ => deriv (fun r => v (q.1,r)) q.2) :=
    measurable_deriv_with_param (f := fun x y => v (x,y)) hv.continuous
  have hi : IntegrableOn (fun q => ‖P q‖ * (K:ℝ)) (Icc a b ×ˢ Icc c d) :=
    (hP.norm.mul continuous_const).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply Integrable.mono hi (hP.measurable.mul hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
  change ‖P q * deriv (fun r => v (q.1,r)) q.2‖ ≤ ‖‖P q‖ * (K : ℝ)‖
  rw [norm_mul, norm_mul, norm_norm]
  exact mul_le_mul_of_nonneg_left ((hb q hq).trans (le_abs_self (K:ℝ))) (norm_nonneg _)

theorem weightedPartial_first_integrable {v P : ℝ × ℝ → ℝ}
    (hv : LocallyLipschitz v) (hP : Continuous P) (a b c d : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => P q * deriv (fun r => v (r,q.2)) q.1)
      (Icc a b ×ˢ Icc c d) := by
  have hswap : LocallyLipschitz (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (show ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) from
      contDiff_snd.prodMk contDiff_fst).locallyLipschitz
  have hh := weightedPartial_integrable (hv.comp hswap) (hP.comp continuous_swap) c d a b
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hh ⊢
  exact (integrable_swap_iff (f := fun q : ℝ × ℝ =>
    P q * deriv (fun r => v (r,q.2)) q.1)).mp hh

theorem rectangleIntegral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F (Ioc a b ×ˢ Ioc c d)) :
    (∫ q in Ioc a b ×ˢ Ioc c d, F q) = ∫ x in a..b, ∫ y in c..d, F (x,y) := by
  rw [Measure.volume_eq_prod] at hF ⊢
  rw [setIntegral_prod F hF, intervalIntegral.integral_of_le hab]
  simp only [intervalIntegral.integral_of_le hcd]

/-- Divergence theorem on a rectangle with a locally Lipschitz test. Each
coefficient derivative is integrated against the test in the physical
rectangle. The two input derivative equalities are ordinary calculus. -/
theorem rectangle_flux {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {v P Q D₁ D₂ : ℝ × ℝ → ℝ} (hv : LocallyLipschitz v)
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) (hD₁ : Continuous D₁) (hD₂ : Continuous D₂)
    (h₁ : ∀ y ∈ uIcc c d, ∀ x ∈ uIcc a b, deriv (fun t => P (t,y)) x = D₁ (x,y))
    (h₂ : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, deriv (fun t => Q (x,t)) y = D₂ (x,y)) :
    (∫ x in a..b, ∫ y in c..d,
      P (x,y) * deriv (fun t => v (t,y)) x + Q (x,y) * deriv (fun t => v (x,t)) y) =
      (∫ y in c..d, P (b,y) * v (b,y) - P (a,y) * v (a,y)) +
      (∫ x in a..b, Q (x,d) * v (x,d) - Q (x,c) * v (x,c)) -
      ∫ x in a..b, ∫ y in c..d, (D₁ (x,y) + D₂ (x,y)) * v (x,y) := by
  let i₁ := fun q : ℝ × ℝ => P q * deriv (fun t => v (t,q.2)) q.1
  let i₂ := fun q : ℝ × ℝ => Q q * deriv (fun t => v (q.1,t)) q.2
  let A := Ioc a b ×ˢ Ioc c d
  have hsub : A ⊆ Icc a b ×ˢ Icc c d := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hi₁ : IntegrableOn i₁ A := (weightedPartial_first_integrable hv hP.continuous a b c d).mono_set hsub
  have hi₂ : IntegrableOn i₂ A := (weightedPartial_integrable hv hQ.continuous a b c d).mono_set hsub
  have hiD (D : ℝ × ℝ → ℝ) (hD : Continuous D) :
      IntegrableOn (fun q => D q * v q) A :=
    ((hD.mul hv.continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hswap : LocallyLipschitz (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (show ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) from
      contDiff_snd.prodMk contDiff_fst).locallyLipschitz
  have hfirst := rectangleComponentIBP hv.continuous hP.continuous hD₁
    (fun y _ => sliceAC (hv.comp hswap) y a b)
    (fun y _ => (hP.comp (contDiff_id.prodMk contDiff_const)).contDiffOn.absolutelyContinuousOnInterval)
    h₁
  have hsecond := rectangleComponentIBP (v := v ∘ Prod.swap) (P := Q ∘ Prod.swap) (D := D₂ ∘ Prod.swap)
    (hv.continuous.comp continuous_swap) (hQ.continuous.comp continuous_swap) (hD₂.comp continuous_swap)
    (fun x _ => sliceAC hv x c d)
    (fun x _ => (hQ.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.absolutelyContinuousOnInterval)
    h₂
  simp only [Function.comp_apply, Prod.swap_prod_mk] at hsecond
  have swapF (F : ℝ × ℝ → ℝ) (hi : IntegrableOn F A) :
      (∫ x in a..b, ∫ y in c..d, F (x,y)) = ∫ y in c..d, ∫ x in a..b, F (x,y) := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    rw [uIoc_of_le hab, uIoc_of_le hcd]
    change IntegrableOn F (Ioc a b ×ˢ Ioc c d)
    exact hi
  have hRD : (∫ x in a..b, ∫ y in c..d, (D₁ (x,y)+D₂ (x,y))*v (x,y)) =
      (∫ x in a..b, ∫ y in c..d, D₁ (x,y)*v (x,y)) +
      ∫ x in a..b, ∫ y in c..d, D₂ (x,y)*v (x,y) := by
    simp only [add_mul]
    exact ((rectangleIntegral hab hcd ((hiD _ hD₁).add (hiD _ hD₂))).symm.trans
      (integral_add (hiD _ hD₁) (hiD _ hD₂))).trans
        (congrArg₂ (·+·) (rectangleIntegral hab hcd (hiD _ hD₁)) (rectangleIntegral hab hcd (hiD _ hD₂)))
  rw [hRD]
  calc
    _ = (∫ q in A, i₁ q + i₂ q) := (rectangleIntegral hab hcd (hi₁.add hi₂)).symm
    _ = (∫ q in A, i₁ q) + ∫ q in A, i₂ q := integral_add hi₁ hi₂
    _ = _ := by
      rw [rectangleIntegral hab hcd hi₁, rectangleIntegral hab hcd hi₂, swapF i₁ hi₁]
      dsimp only [i₁,i₂]
      rw [hfirst, hsecond, ← swapF _ (hiD _ hD₁)]
      ring

end
end
end ShiftedAuction.Boundary
