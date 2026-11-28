import ShiftedAuction.SaleWeights
import ShiftedAuction.Integrability

/-! Only the winner's common bundle field has a singularity.
The other terms are affine on a finite number of measurable sale cells. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory Menu Sale

def bundlePart (r : Option ℝ) (S : Bid → Bid → Allocation) (p : Profile) : Allocation :=
  match winner r p with
  | some bundle₁ => S p.1 p.2
  | some bundle₂ => S p.2 p.1
  | _ => (0,0)

private theorem split_part {c r S} (p : Profile) :
    (saleWeights c r S).first p =
      bundlePart r S p + (saleWeights c r (fun _ _ => (0,0))).first p ∧
    (saleWeights c r S).second p =
      bundlePart r S p + (saleWeights c r (fun _ _ => (0,0))).second p := by
  cases h : winner r p with
  | none => simp [saleWeights,bundlePart,h,outcomeWeights]
  | some a =>
    cases a <;> simp [saleWeights,bundlePart,h,outcomeWeights] <;>
      constructor <;> ext <;> change _ = _ + (0+c) <;> rw [zero_add] <;> rfl

private theorem baseline_integrable (c : ℝ) (r : Option ℝ) :
    Integrable (saleWeights c r (fun _ _ => (0,0))).first volume ∧
    Integrable (saleWeights c r (fun _ _ => (0,0))).second volume := by
  let w := fun o (p : Profile) => outcomeWeights c (fun _ _ => (0,0)) p o
  have hw (o : Option Sale) : Continuous (w o) := by
    cases o with
    | none => exact continuous_const
    | some a =>
      cases a with
      | bundle₁ | bundle₂ => exact continuous_const
      | split₁₂ | split₂₁ =>
        change Continuous (fun p : Profile => ((3*(p.1.1:ℝ)/2-_/2+c,3*(p.1.2:ℝ)/2-_/2+c),
          (3*(p.2.1:ℝ)/2-_/2+c,3*(p.2.2:ℝ)/2-_/2+c)))
        fun_prop
  have h (g : (Allocation × Allocation) → ℝ) (hg : Continuous g) :
      Integrable (fun p => g (w (winner r p) p)) volume :=
    integrable_winner_branches r (fun o p => g (w o p)) (fun o => (hg.comp (hw o)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  exact ⟨(h _ (continuous_fst.comp continuous_fst)).prodMk (h _ (continuous_snd.comp continuous_fst)),
    (h _ (continuous_fst.comp continuous_snd)).prodMk (h _ (continuous_snd.comp continuous_snd))⟩

theorem saleWeights_integrable {c : ℝ} {r : Option ℝ} {S : Bid → Bid → Allocation}
    (hS : Integrable (bundlePart r S) volume) :
    Integrable (saleWeights c r S).first volume ∧ Integrable (saleWeights c r S).second volume := by
  obtain ⟨ha,hb⟩ := baseline_integrable c r
  exact ⟨(hS.add ha).congr (Filter.Eventually.of_forall fun p => (split_part p).1.symm),
    (hS.add hb).congr (Filter.Eventually.of_forall fun p => (split_part p).2.symm)⟩

theorem saleWeights_integrable_of_bound {c : ℝ} {r : Option ℝ} {S : Bid → Bid → Allocation}
    {a b : ℝ} (hS : AEStronglyMeasurable (bundlePart r S) volume)
    (hb : ∀ᵐ p : Profile, ‖bundlePart r S p‖ ≤ a+b*((total p.1)⁻¹+(total p.2)⁻¹)) :
    Integrable (saleWeights c r S).first volume ∧ Integrable (saleWeights c r S).second volume :=
  saleWeights_integrable ((profile_reciprocal_integrable a b).mono' hS hb)

end ShiftedAuction
