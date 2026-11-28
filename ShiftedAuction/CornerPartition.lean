module

public import ShiftedAuction.CornerTraces
public import ShiftedAuction.CornerWinner
import Mathlib.Tactic

/-! # Partition of the physical winner trapezoid

The partition is half-open to make the sets disjoint. The switching curves
have zero area, so the choice of branch on their graphs leaves all area
integrals unchanged.
-/

namespace ShiftedAuction.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Set

theorem ae_off_level_graph {f : ℝ → ℝ} (hf : Measurable f) :
    ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ f (q.1+q.2) := by
  have h : ∀ᵐ q : ℝ × ℝ ∂volume, q.2 ≠ f q.1 := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × ℝ => q.2 ≠ f q.1)
      (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl).mpr
    exact Filter.Eventually.of_forall (fun s => Measure.ae_ne volume (f s))
  exact measurePreserving_levelShear.symm.quasiMeasurePreserving.ae h

theorem ae_off_total (b : ℝ) : ∀ᵐ q : ℝ × ℝ ∂volume, q.1+q.2 ≠ b := by
  have h : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ b := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ b)
      (measurableSet_eq_fun measurable_fst measurable_const).compl).mpr
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) b] with s hs
    exact Filter.Eventually.of_forall fun _ => hs
  exact measurePreserving_levelShear.symm.quasiMeasurePreserving.ae h

theorem levelCell_split {a b : ℝ} {lo mid hi : ℝ → ℝ}
    (hm : ∀ s ∈ Ioc a b, lo s ≤ mid s ∧ mid s ≤ hi s) :
    levelCell a b lo hi = levelCell a b lo mid ∪ levelCell a b mid hi ∧
      Disjoint (levelCell a b lo mid) (levelCell a b mid hi) := by
  constructor
  · ext q
    change (_ ∧ _ < _ ∧ _ ≤ _) ↔ (_ ∧ _ < _ ∧ _ ≤ _) ∨ (_ ∧ _ < _ ∧ _ ≤ _)
    constructor
    · rintro ⟨hs,hl,hh⟩
      rcases le_or_gt q.1 (mid (q.1+q.2)) with h | h
      · exact Or.inl ⟨hs,hl,h⟩
      · exact Or.inr ⟨hs,h,hh⟩
    · rintro (⟨hs,hl,hh⟩ | ⟨hs,hl,hh⟩)
      · exact ⟨hs,hl,hh.trans (hm _ hs).2⟩
      · exact ⟨hs,(hm _ hs).1.trans_lt hl,hh⟩
  · apply disjoint_left.mpr
    intro q hl hr
    exact (not_lt.mpr hl.2.2) hr.2.1

theorem integral_levelCell_split {a b : ℝ} {lo mid hi : ℝ → ℝ}
    (hmid : Measurable mid) (hhi : Measurable hi)
    (hm : ∀ s ∈ Ioc a b, lo s ≤ mid s ∧ mid s ≤ hi s) {f : ℝ × ℝ → ℝ}
    (hleft : IntegrableOn f (levelCell a b lo mid))
    (hright : IntegrableOn f (levelCell a b mid hi)) :
    (∫ q in levelCell a b lo hi, f q) =
      (∫ q in levelCell a b lo mid, f q) + ∫ q in levelCell a b mid hi, f q := by
  obtain ⟨heq,hd⟩ := levelCell_split hm
  rw [heq, setIntegral_union hd (measurableSet_levelCell hmid hhi) hleft hright]

/-- Bounds defining one of the three pieces automatically enclose the
corresponding physical cell in the positive square. -/
theorem levelCell_subset_square {a b : ℝ} {lo hi : ℝ → ℝ}
    (h : ∀ s ∈ Ioc a b, 0 ≤ lo s ∧ hi s ≤ s) :
    levelCell a b lo hi ⊆ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b := by
  intro q hq
  obtain ⟨hs,hx,hx'⟩ := hq
  obtain ⟨hl,hh⟩ := h _ hs
  have hx0 : 0 ≤ q.1 := (hl.trans_lt hx).le
  have hy0 : 0 ≤ q.2 := by linarith
  exact ⟨⟨hx0,by linarith [hs.2]⟩, ⟨hy0,by linarith [hs.2]⟩⟩

/-- Physical integrand of the actual clipped vector field for fixed
opponent total `z`. -/
def cornerPhysicalFlux (Z e z : ℝ) (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  let o := cornerField Z e (q.1+q.2) q.1 z
  o.1 * partialX v q + o.2 * partialY v q

theorem corner_flux_branches_ae {e z Z : ℝ} (ht : 0 < max e z) (htZ : max e z < Z)
    (hZ : Z ≤ 1/3) (v : ℝ × ℝ → ℝ) :
    let t := max e z
    let f := switchX t Z
    let g := fun s => s-f s
    let k := fun s => center s t
    let w := side Z
    (cornerPhysicalFlux Z e z v =ᵐ[volume.restrict (levelCell t Z (fun _ => 0) f)]
      physicalFlux v (fun _ => 0) w) ∧
    (cornerPhysicalFlux Z e z v =ᵐ[volume.restrict (levelCell t Z f g)]
      physicalFlux v k k) ∧
    (cornerPhysicalFlux Z e z v =ᵐ[volume.restrict (levelCell t Z g id)]
      physicalFlux v w (fun _ => 0)) := by
  let t := max e z
  let f := switchX t Z
  let g := fun s => s-f s
  have hf : Continuous f := by unfold f switchX streamSlope; fun_prop
  have hg : Continuous g := continuous_id.sub hf
  have h₁ := measurableSet_levelCell (a := t) (b := Z) (lo := fun _ => 0) measurable_const hf.measurable
  have h₂ := measurableSet_levelCell (a := t) (b := Z) hf.measurable hg.measurable
  have h₃ := measurableSet_levelCell (a := t) (b := Z) hg.measurable measurable_id
  have gates (s : ℝ) (hs : s ∈ Ioc t Z) : f s ≤ g s := by
    have h := (switchX_bounds ht htZ hZ hs.1.le hs.2).2
    change switchX t Z s ≤ s - switchX t Z s
    linarith
  refine ⟨?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem h₁,
      ae_restrict_of_ae (μ := volume) (s := levelCell t Z (fun _ => 0) f)
        (ae_off_level_graph hf.measurable)] with q hq hne
    have hl : q.1 < f (q.1+q.2) := lt_of_le_of_ne hq.2.2 hne
    have hr : ¬g (q.1+q.2) < q.1 := not_lt.mpr (hl.le.trans (gates _ hq.1))
    unfold cornerPhysicalFlux physicalFlux
    rw [cornerField_branches ht htZ hZ hq.1.1.le hq.1.2, if_neg hr, if_pos hl]
  · filter_upwards [ae_restrict_mem h₂] with q hq
    have hl : ¬q.1 < f (q.1+q.2) := not_lt.mpr hq.2.1.le
    have hr : ¬g (q.1+q.2) < q.1 := not_lt.mpr hq.2.2
    unfold cornerPhysicalFlux physicalFlux
    rw [cornerField_branches ht htZ hZ hq.1.1.le hq.1.2, if_neg hr, if_neg hl]
  · filter_upwards [ae_restrict_mem h₃] with q hq
    have hr : g (q.1+q.2) < q.1 := hq.2.1
    unfold cornerPhysicalFlux physicalFlux
    rw [cornerField_branches ht htZ hZ hq.1.1.le hq.1.2, if_pos hr]

end
end
end ShiftedAuction.Boundary
