module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Fubini's theorem in the physical loser polygon. Axis pieces and the
endpoint trace are integrated separately, so the area uses half-open rows. -/

namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open MeasureTheory Set

/-- The loser polygon clipped to the rectangle with side lengths a,b, and
to the level s. The physical first coordinate is x and the second is t. -/
def polygon (a b s : ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 ∈ Ioc 0 (min b s) ∧ q.1 ∈ Ioc 0 (min a (s-q.2))}

theorem polygon_mem {a b s x t : ℝ} :
    (x,t) ∈ polygon a b s ↔ 0 < x ∧ x ≤ a ∧ 0 < t ∧ t ≤ b ∧ x+t ≤ s := by
  simp only [polygon, mem_ofPred_eq,mem_Ioc,le_min_iff]
  constructor
  · rintro ⟨⟨ht,htb,_⟩,hx,hxa,hxs⟩
    exact ⟨hx,hxa,ht,htb,by linarith⟩
  · rintro ⟨hx,hxa,ht,htb,hxt⟩
    exact ⟨⟨ht,htb,by linarith⟩,hx,hxa,by linarith⟩

theorem polygon_swap {a b s : ℝ} (q : ℝ × ℝ) :
    q.swap ∈ polygon a b s ↔ q ∈ polygon b a s := by
  rcases q with ⟨x,t⟩
  change (t,x) ∈ _ ↔ (x,t) ∈ _
  rw [polygon_mem, polygon_mem, add_comm t x]
  tauto

theorem measurableSet_polygon (a b s : ℝ) : MeasurableSet (polygon a b s) := by
  apply (measurable_snd measurableSet_Ioc).inter
  apply (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_fst).inter
  exact measurableSet_le measurable_fst (measurable_const.min (measurable_const.sub measurable_snd))

theorem integral_polygon_rows {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (polygon a b s)) :
    (∫ q in polygon a b s, f q) = ∫ t in (0:ℝ)..min b s, ∫ x in (0:ℝ)..min a (s-t), f (x,t) := by
  classical
  let K := (polygon a b s).indicator f
  have hK : Integrable K := (integrable_indicator_iff (measurableSet_polygon a b s)).2 hf
  calc
    _ = ∫ q : ℝ × ℝ, K q := (integral_indicator (measurableSet_polygon a b s)).symm
    _ = ∫ t : ℝ, ∫ x : ℝ, K (x,t) := by
      rw [Measure.volume_eq_prod] at hK ⊢
      exact integral_prod_symm _ hK
    _ = ∫ t : ℝ, (Ioc 0 (min b s)).indicator (fun t => ∫ x in (0:ℝ)..min a (s-t), f (x,t)) t := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Ioc 0 (min b s)
      · have hx : 0 ≤ min a (s-t) := le_min ha (sub_nonneg.mpr (ht.2.trans (min_le_right ..)))
        rw [indicator_of_mem ht, intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Ioc]
        apply integral_congr_ae
        filter_upwards with x
        by_cases h : x ∈ Ioc 0 (min a (s-t))
        · exact (indicator_of_mem (s := polygon a b s) ⟨ht,h⟩ f).trans
            (indicator_of_mem h (fun u : ℝ => f (u,t))).symm
        · have hn : (x,t) ∉ polygon a b s := fun hp => h hp.2
          simp only [K,indicator_of_notMem hn, indicator_of_notMem h]
      · rw [indicator_of_notMem ht]
        have he : (fun x => K (x,t)) = fun _ => 0 := by
          funext x
          exact indicator_of_notMem (fun h : (x,t) ∈ polygon a b s => ht h.1) f
        simp [he]
    _ = _ := by rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (le_min hb hs)]

theorem integral_polygon_columns {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (polygon a b s)) :
    (∫ q in polygon a b s, f q) = ∫ x in (0:ℝ)..min a s, ∫ t in (0:ℝ)..min b (s-x), f (x,t) := by
  classical
  let K := (polygon a b s).indicator f
  let g := fun q : ℝ × ℝ => f q.swap
  have heq : (polygon b a s).indicator g = fun q => K q.swap := by
    funext q
    by_cases h : q ∈ polygon b a s
    · simp only [K,g,indicator_of_mem h,indicator_of_mem ((polygon_swap q).2 h)]
    · simp only [K,g,indicator_of_notMem h,indicator_of_notMem (mt (polygon_swap q).1 h)]
  have hK : Integrable K := (integrable_indicator_iff (measurableSet_polygon a b s)).2 hf
  have hG : IntegrableOn g (polygon b a s) := by
    apply (integrable_indicator_iff (measurableSet_polygon b a s)).1
    rw [heq,Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod] at hK
    exact hK.swap
  calc
    _ = ∫ q : ℝ × ℝ, K q := (integral_indicator (measurableSet_polygon a b s)).symm
    _ = ∫ q : ℝ × ℝ, K q.swap := by
      rw [Measure.volume_eq_prod]
      exact (integral_prod_swap K).symm
    _ = ∫ q in polygon b a s, g q := by rw [← heq, integral_indicator (measurableSet_polygon b a s)]
    _ = _ := integral_polygon_rows hb ha hs hG

end
end
end ShiftedAuction.Rows
