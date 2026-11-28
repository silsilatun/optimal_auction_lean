module

public import ShiftedAuction.LowDensity
public import ShiftedAuction.OuterField

/-! # The profile across the two boundaries of the polynomial band -/

namespace ShiftedAuction

@[expose] public section
noncomputable section

open Set Filter Topology

private theorem paste_derivative {f g df dg : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (he : f a = g a) (hd : df a = dg a) (t : ℝ) :
    HasDerivAt (fun z => if z < a then f z else g z) (if t<a then df t else dg t) t := by
  rcases lt_trichotomy t a with h | heq | h
  · rw [ite_eq_left h]
    apply (hf t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    exact ite_eq_left hz
  · subst t
    rw [ite_eq_right (lt_irrefl a)]
    have hl : HasDerivWithinAt (fun z => if z<a then f z else g z) (dg a) (Iic a) a := by
      rw [← hd]
      apply (hf a).hasDerivWithinAt.congr_of_mem _ (show a ∈ Iic a from le_rfl)
      intro z hz
      rcases hz.eq_or_lt with rfl | hza
      · simpa using he.symm
      · exact ite_eq_left hza
    have hr : HasDerivWithinAt (fun z => if z<a then f z else g z) (dg a) (Ici a) a := by
      apply (hg a).hasDerivWithinAt.congr_of_mem _ (show a ∈ Ici a from le_rfl)
      exact fun z hz => ite_eq_right (not_lt.mpr hz)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [ite_eq_right h.not_gt]
    apply (hg t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    exact ite_eq_right hz.not_gt

private theorem profile_middle_right (x : ℝ) :
    (if x < 1/3 then bandProfile x else 0) = (if x ≤ 1/3 then bandProfile x else 0) := by
  rcases lt_trichotomy x (1/3) with h | rfl | h
  · simp only [ite_eq_left h, ite_eq_left h.le]
  · norm_num [bandProfile]
  · simp only [ite_eq_right (not_lt.mpr h.le), ite_eq_right h.not_ge]

private theorem primitive_middle_right (x : ℝ) :
    (if x < 1/3 then bandPrimitive x else 11/384) =
      (if x ≤ 1/3 then bandPrimitive x else 11/384) := by
  rcases lt_trichotomy x (1/3) with h | rfl | h
  · simp only [ite_eq_left h, ite_eq_left h.le]
  · norm_num [bandPrimitive]
  · simp only [ite_eq_right (not_lt.mpr h.le), ite_eq_right h.not_ge]

private def clippedSlope (x : ℝ) : ℝ :=
  if x < -1/3 then 0 else if x < 1/3 then -bandSlopeMagnitude x else 0

private theorem clippedSlope_eq (x : ℝ) : clippedSlope x = outerKappa x := by
  unfold clippedSlope outerKappa
  simp only [abs_le]
  by_cases h₁ : x < -1/3
  · simp only [ite_eq_left h₁, ite_eq_right (show ¬ (-(1/3:ℝ) ≤ x ∧ x ≤ 1/3) from
      fun h => by linarith [h.1])]
  · rw [ite_eq_right h₁]
    rcases lt_trichotomy x (1/3) with h | rfl | h
    · rw [ite_eq_left h, ite_eq_left (show -(1/3:ℝ) ≤ x ∧ x ≤ 1/3 from ⟨by linarith, h.le⟩)]
      unfold bandSlopeMagnitude
      ring
    · norm_num
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (show ¬ (-(1/3:ℝ) ≤ x ∧ x ≤ 1/3) from
        fun h' => h.not_ge h'.2)]

theorem hasDerivAt_outerProfile (x : ℝ) : HasDerivAt outerProfile (outerKappa x) x := by
  have hp := paste_derivative (a := (1/3:ℝ)) hasDerivAt_bandProfile
    (fun t => hasDerivAt_const t (0:ℝ)) (by norm_num [bandProfile])
    (by norm_num [bandSlopeMagnitude])
  have h := paste_derivative (a := -(1:ℝ)/3) (fun t => hasDerivAt_const t (1/2:ℝ)) hp
    (by norm_num [bandProfile]) (by norm_num [bandSlopeMagnitude]) x
  rw [← clippedSlope_eq]
  convert h using 1
  · funext t
    simp only [outerProfile, profile_middle_right]
  · rfl

theorem hasDerivAt_outerPrimitive (x : ℝ) : HasDerivAt outerPrimitive (outerProfile x) x := by
  have hp := paste_derivative (a := (1/3:ℝ)) hasDerivAt_bandPrimitive
    (fun t => hasDerivAt_const t (11/384:ℝ)) (by norm_num [bandPrimitive]) (by norm_num [bandProfile])
  have hlin : ∀ t : ℝ, HasDerivAt (fun z : ℝ => z/2+11/384) (1/2) t := fun t =>
    ((hasDerivAt_id t).div_const 2).add_const (11/384)
  have h := paste_derivative (a := -(1:ℝ)/3) hlin hp
    (by norm_num [bandPrimitive]) (by norm_num [bandProfile]) x
  convert h using 1
  · funext t
    simp only [outerPrimitive, primitive_middle_right]
  · simp only [outerProfile, profile_middle_right]

theorem outerPrimitive_eq_integral (s : ℝ) :
    outerPrimitive s = ∫ t in 0..s, outerProfile t := by
  have hc : Continuous outerProfile := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_outerProfile x).continuousAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => hasDerivAt_outerPrimitive t) (hc.intervalIntegrable _ _)
  simpa [show outerPrimitive 0 = 0 by norm_num [outerPrimitive,bandPrimitive]] using h.symm

end
end
end ShiftedAuction
