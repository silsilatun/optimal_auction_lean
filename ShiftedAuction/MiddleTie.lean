module

public import ShiftedAuction.MiddleEdges

/-! Tie ends on the strip and the middle top levels. The profile vanishes above
one third. The only genuinely bivariate estimate is needed when both tie
coordinates lie in its polynomial band. -/

namespace ShiftedAuction.OuterField

@[expose] public section
noncomputable section
open Set

def tieBase (e : ℝ) : ℝ := 1/2-3*e/2-outerProfile e

theorem tieBase_nonneg {e : ℝ} (hlo : -(1/3:ℝ) ≤ e) (hhi : e ≤ 1/3) :
    0 ≤ tieBase e := by
  rw [tieBase,outerProfile,if_neg (by linarith),if_pos hhi]
  apply interval_of_halfline (P := fun x => 0 ≤ 1/2-3*x/2-bandProfile x) hlo hhi
  · norm_num [bandProfile]
  · intro t ht
    dsimp [bandProfile]
    field_simp
    ring_nf
    positivity

theorem slope_zero_on_plateau {s : ℝ} (hs : 1/3 ≤ s) : outerKappa s = 0 := by
  rcases hs.eq_or_lt with rfl | h
  · norm_num [outerKappa]
  · exact if_neg (fun ha => h.not_ge (abs_le.mp ha).2)

private theorem band_ht {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/3)
    (hq : 0 ≤ q) (hq' : q ≤ 1/3) :
    0 ≤ 1/2 - 3*(p-q)/2 - bandProfile (p-q) + (1-p)*bandSlopeMagnitude (p-q) -
      (bandProfile q + bandSlopeMagnitude q)*(1 - bandPrimitive p/(11/384)) := by
  have H (a b r t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (ht : 0 ≤ t)
      (hab : 0 < a+b) (hrt : 0 < r+t) :
      let x := a/(3*(a+b))
      let y := r/(3*(r+t))
      0 ≤ 1/2 - 3*(x-y)/2 - bandProfile (x-y) + (1-x)*bandSlopeMagnitude (x-y) -
        (bandProfile y + bandSlopeMagnitude y)*(1-bandPrimitive x/(11/384)) := by
    dsimp [bandProfile,bandSlopeMagnitude,bandPrimitive]
    field_simp
    ring_nf
    positivity
  have h := H (3*p) (1-3*p) (3*q) (1-3*q) (by positivity) (by linarith)
    (by positivity) (by linarith) (by linarith) (by linarith)
  simpa only [add_sub_cancel, mul_one, mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)] using h

private theorem slope_band {z : ℝ} (hlo : -(1/3:ℝ) ≤ z) (hhi : z ≤ 1/3) :
    outerKappa z = -bandSlopeMagnitude z := by
  rw [outerKappa,if_pos (abs_le.mpr ⟨hlo,hhi⟩)]
  unfold bandSlopeMagnitude
  ring

def stripEndSlack (s p q : ℝ) : ℝ :=
  tieBase (p-q) - (1-p)*outerKappa (p-q) +
    (outerProfile (s-q)-outerKappa (s-q))*tail s (s-p) -
    (outerProfile q-outerKappa q)*tail s p +
    (2-s)*outerProfile (s-q)*outerProfile (s-p)/outerPrimitive s

theorem middle_strip_end {s p q : ℝ} (hs : 1/3 ≤ s) (hs' : s ≤ 1)
    (hp : 0 ≤ p) (hps : p ≤ s) (hq : 0 ≤ q) (hqs : q ≤ s)
    (hd : |p-q| ≤ 1/3) : 0 ≤ stripEndSlack s p q := by
  obtain ⟨hed,heD⟩ := abs_le.mp hd
  have hi := primitive_pos (by linarith : 0 < s)
  have h₁ := mul_nonneg
    (sub_nonneg.mpr ((profileSlope_nonpos (s-q)).trans (outerProfile_nonneg (sub_nonneg.mpr hqs))))
    (tail_nonneg hi (sub_nonneg.mpr hps) (by linarith : s-p ≤ s))
  have h₂ := div_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 2-s by linarith)
    (outerProfile_nonneg (sub_nonneg.mpr hqs))) (outerProfile_nonneg (sub_nonneg.mpr hps))) hi.le
  have hbase := tieBase_nonneg hed heD
  have hk := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-p by linarith) (profileSlope_nonpos (p-q))
  unfold stripEndSlack
  by_cases hp' : 1/3 ≤ p
  · rw [show tail s p = 0 by rw [tail,primitive_plateau hp',primitive_plateau hs]; norm_num]
    linarith only [h₁,h₂,hbase,hk]
  by_cases hq' : 1/3 ≤ q
  · rw [profile_zero_on_plateau hq',slope_zero_on_plateau hq']
    linarith only [h₁,h₂,hbase,hk]
  have hp3 := le_of_lt (lt_of_not_ge hp')
  have hq3 := le_of_lt (lt_of_not_ge hq')
  have h := band_ht hp hp3 hq hq3
  have heq : 0 ≤ tieBase (p-q) - (1-p)*outerKappa (p-q) -
      (outerProfile q-outerKappa q)*tail s p := by
    rw [tieBase,tail,primitive_plateau hs,slope_band hed heD,slope_band (by linarith : -(1/3:ℝ) ≤ q) hq3]
    simp only [outerPrimitive,outerProfile,if_neg (show ¬p < -(1:ℝ)/3 by linarith),
      if_neg (show ¬q < -(1:ℝ)/3 by linarith),if_neg (show ¬p-q < -(1:ℝ)/3 by linarith),
      if_pos heD,if_pos hp3,if_pos hq3]
    linarith only [h]
  linarith only [h₁,h₂,heq]

private theorem tail_vs_profile {u σ : ℝ} (hu : 0 ≤ u) (hσ : 1/3 ≤ σ) :
    tail σ u ≤ σ*outerProfile u/outerPrimitive σ := by
  rw [tail,primitive_plateau hσ]
  by_cases hu' : 1/3 ≤ u
  · rw [primitive_plateau hu',profile_zero_on_plateau hu']
    norm_num
  have hub : u ≤ 1/3 := (lt_of_not_ge hu').le
  have hb : 1-bandPrimitive u/(11/384) ≤ (1/3)*bandProfile u/(11/384) := by
    apply interval_of_halfline (P := fun z => 1-bandPrimitive z/(11/384) ≤ (1/3)*bandProfile z/(11/384)) hu hub
    · norm_num [bandProfile,bandPrimitive]
    · intro t ht
      dsimp [bandProfile,bandPrimitive]
      apply sub_nonneg.mp
      field_simp
      ring_nf
      positivity
  have hp := outerProfile_nonneg hu
  simp only [outerProfile,if_neg (show ¬u < -(1:ℝ)/3 by linarith),if_pos hub] at hp ⊢
  rw [outerPrimitive,if_neg (show ¬u < -(1:ℝ)/3 by linarith),if_pos hub]
  linarith [mul_le_mul_of_nonneg_right hσ hp]

def topEndSlack (σ u₁ u₂ e : ℝ) : ℝ :=
  tieBase e - u₁*outerKappa e + outerProfile (u₁+e)*tail σ u₁ +
    outerProfile (u₂-e)*(σ*outerProfile u₂/outerPrimitive σ - tail σ u₂)

theorem middle_top_end {σ u₁ u₂ e : ℝ} (hσ : 1/3 ≤ σ)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hs : u₁+u₂=σ)
    (hv₁ : 0 ≤ u₁+e) (hv₂ : 0 ≤ u₂-e) (he : |e| ≤ 1/3) :
    0 ≤ topEndSlack σ u₁ u₂ e := by
  obtain ⟨heL,heU⟩ := abs_le.mp he
  have hi := primitive_pos (by linarith : 0 < σ)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hu₁ (profileSlope_nonpos e)
  have h₂ := mul_nonneg (outerProfile_nonneg hv₁) (tail_nonneg hi hu₁ (by linarith : u₁≤σ))
  have h₃ := mul_nonneg (outerProfile_nonneg hv₂) (sub_nonneg.mpr (tail_vs_profile hu₂ hσ))
  unfold topEndSlack
  linarith only [tieBase_nonneg heL heU,h₁,h₂,h₃]

end
end
end ShiftedAuction.OuterField
