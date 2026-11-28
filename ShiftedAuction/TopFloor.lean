module

public import ShiftedAuction.MiddleEdges

/-! The high-level F1 component floor for the actual stream field. -/

namespace ShiftedAuction.OuterField

@[expose] public section
noncomputable section
open Set

theorem profile_antitone : Antitone outerProfile := by
  apply antitone_of_deriv_nonpos (fun x => (hasDerivAt_outerProfile x).differentiableAt)
  intro x
  rw [(hasDerivAt_outerProfile x).deriv]
  exact profileSlope_nonpos x

theorem profile_le_quarter {x : ℝ} (hx : 0 ≤ x) : outerProfile x ≤ 1/4 := by
  have h := profile_antitone hx
  rwa [show outerProfile 0 = 1/4 by norm_num [outerProfile,bandProfile]] at h

theorem profile_nonneg_all (x : ℝ) : 0 ≤ outerProfile x := by
  rcases le_total 0 x with hx | hx
  · exact outerProfile_nonneg hx
  · linarith only [profile_mirror x, profile_le_quarter (neg_nonneg.mpr hx)]

private theorem primitive_bounds {σ : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    σ*outerProfile σ ≤ outerPrimitive σ ∧ (11/384)*σ ≤ outerPrimitive σ := by
  by_cases h : σ ≤ 1/3
  · simp only [outerPrimitive,outerProfile,ite_eq_right (show ¬σ < -(1:ℝ)/3 by linarith),ite_eq_left h]
    apply interval_of_halfline
      (P := fun z => z*bandProfile z ≤ bandPrimitive z ∧ (11/384)*z ≤ bandPrimitive z) hs h
    · norm_num [bandProfile,bandPrimitive]
    · intro t ht
      dsimp [bandProfile,bandPrimitive]
      constructor <;> apply sub_nonneg.mp <;> field_simp <;> ring_nf <;> positivity
  · rw [profile_zero_on_plateau (lt_of_not_ge h).le,primitive_plateau (lt_of_not_ge h).le]
    constructor <;> linarith

theorem topTail_bounds {σ u : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ σ) : 0 ≤ topTailDerivative σ u ∧ topTailDerivative σ u ≤ 1 := by
  have hI := primitive_pos hσ
  have huI := primitive_nonneg hu
  have hP := outerProfile_nonneg hσ.le
  refine ⟨add_nonneg (tail_nonneg hI hu hu')
    (div_nonneg (mul_nonneg (mul_nonneg hσ.le huI) hP) (sq_nonneg _)),?_⟩
  have h := mul_nonneg huI (sub_nonneg.mpr (primitive_bounds hσ.le hσ').1)
  have heq : topTailDerivative σ u = 1 -
      outerPrimitive u*(outerPrimitive σ-σ*outerProfile σ)/(outerPrimitive σ)^2 := by
    unfold topTailDerivative tail
    field_simp [hI.ne']
    <;> ring
  rw [heq]
  exact sub_le_self _ (div_nonneg h (sq_nonneg _))

def topBaseEntry (h l : ℝ × ℝ) :=
  3*h.1/2-1/2 + outerProfile (h.1-l.1) + (1-h.1)*outerKappa (h.2-l.2)
    - outerProfile (1-l.1)*topTailDerivative (2-sumValue h) (1-h.1)
    + outerProfile (1-l.2)*(topTailDerivative (2-sumValue h) (1-h.2)
      -(2-sumValue h)*outerProfile (1-h.2)/outerPrimitive (2-sumValue h))

theorem top_base_bound {h l : ℝ × ℝ}
    (hs : 1 < sumValue h) (hs' : sumValue h < 2)
    (h₁ : h.1 ∈ Icc 0 1) (h₂ : h.2 ∈ Icc 0 1)
    (l₁ : l.1 ≤ 1) (l₂ : l.2 ≤ 1) :
    -2955/704 ≤ topBaseEntry h l := by
  let σ := 2-sumValue h
  have hσ : 0 < σ := sub_pos.mpr hs'
  have hσ' : σ ≤ 1 := by dsimp [σ]; linarith
  have hu₁ := sub_nonneg.mpr h₁.2
  have hu₂ := sub_nonneg.mpr h₂.2
  have hu₁' : 1-h.1 ≤ σ := by dsimp [σ,sumValue]; linarith [h₂.2]
  have hu₂' : 1-h.2 ≤ σ := by dsimp [σ,sumValue]; linarith [h₁.2]
  have hv₁ := sub_nonneg.mpr l₁
  have hv₂ := sub_nonneg.mpr l₂
  have hB₁ := topTail_bounds hσ hσ' hu₁ hu₁'
  have hB₂ := topTail_bounds hσ hσ' hu₂ hu₂'
  have hInput : σ*outerProfile (1-h.2)/outerPrimitive σ ≤ 96/11 := by
    apply (div_le_iff₀ (primitive_pos hσ)).mpr
    linarith only [mul_le_mul_of_nonneg_left (profile_le_quarter hu₂) hσ.le,
      (primitive_bounds hσ.le hσ').2]
  have hlast := mul_le_mul_of_nonneg_left (show -(96/11:ℝ) ≤
    topTailDerivative σ (1-h.2)-σ*outerProfile (1-h.2)/outerPrimitive σ by linarith) (outerProfile_nonneg hv₂)
  have hfirst := mul_le_mul_of_nonneg_left (outerKappa_floor (h.2-l.2)) hu₁
  have he := mul_le_mul (profile_le_quarter hv₁) hB₁.2 hB₁.1 (by norm_num : 0 ≤ (1/4:ℝ))
  unfold topBaseEntry
  change _ ≤ _ + _ + _ - _*topTailDerivative σ _ +
    _*(topTailDerivative σ _ - σ*_/outerPrimitive σ)
  linarith only [profile_nonneg_all (h.1-l.1),hfirst,he,hlast,profile_le_quarter hv₂,h₁.1]

theorem top_f1_component_bound (w : ℝ → ℝ) {h l : ℝ × ℝ}
    (hs : 1 < sumValue h) (hs' : sumValue h < 2) (hr : 1/3 ≤ rho l)
    (h₁ : h.1 ∈ Icc 0 1) (h₂ : h.2 ∈ Icc 0 1)
    (l₁ : l.1 ≤ 1) (l₂ : l.2 ≤ 1) : -2955/704 ≤ (field w h l).1 := by
  rw [top_field_first w hs hs' hr]
  exact top_base_bound hs hs' h₁ h₂ l₁ l₂

theorem top_f1_component_floor (w : ℝ → ℝ) {h l : ℝ × ℝ}
    (hs : 1 < sumValue h) (hs' : sumValue h < 2) (hr : 1/3 ≤ rho l)
    (h₁ : h.1 ∈ Icc 0 1) (h₂ : h.2 ∈ Icc 0 1)
    (l₁ : l.1 ≤ 1) (l₂ : l.2 ≤ 1) :
    -interfaceInv ≤ (field w h l).1 :=
  outer_component_floor (s := sumValue h)
    (Or.inr (Or.inr (Or.inl (top_f1_component_bound w hs hs' hr h₁ h₂ l₁ l₂))))

end
end
end ShiftedAuction.OuterField
