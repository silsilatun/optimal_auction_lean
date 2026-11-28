module
public import ShiftedAuction.TopRowProfile
public import ShiftedAuction.MiddleEdges
import Mathlib.Tactic

/-! The top-family row before its entry into the corrected block. -/

namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open Set Filter Topology OuterField
open MeasureTheory

theorem outer_on_band {v : ℝ} (hv : -(1/3:ℝ) ≤ v) (hV : v ≤ 1/3) :
    outerProfile v = bandProfile v ∧ outerPrimitive v = bandPrimitive v ∧
      outerKappa v = -bandSlopeMagnitude v := by
  simp only [outerProfile,outerPrimitive,if_neg (show ¬v < -1/3 by linarith),if_pos hV,
    outerKappa,if_pos (abs_le.mpr ⟨hv,hV⟩),bandSlopeMagnitude,true_and]
  ring

/-- At the geometric entry a+b=5/3, the partial row mass for the actual
field is nonnegative. Both winner coordinates and both loser coordinates
are allowed to reach the right and top edges of the square. -/
theorem field_top_entry (w : ℝ → ℝ) {x y a b : ℝ}
    (hx : x ≤ 1) (hy : y ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hs : 5/3 ≤ x+y) (hS : x+y < 2) (hL : a+b = 5/3) :
    0 ≤ 3/2*a - (field w (x,y) (a,b)).1 := by
  let s := 2-(x+y)
  have hs' : 0 < s := by dsimp [s]; linarith
  have hS' : s ≤ 1/3 := by dsimp [s]; linarith
  have hband {t : ℝ} (h : t ∈ Icc (-(1/3:ℝ)) (1/3)) := outer_on_band h.1 h.2
  have hAtS := hband (t:=s) ⟨by linarith,hS'⟩
  have hF := top_field_first (h:=(x,y)) (l:=(a,b)) w (by dsimp [sumValue]; linarith)
    (by simpa [sumValue] using hS) (by dsimp [rho,sumValue]; linarith)
  change (field w (x,y) (a,b)).1 = 3*x/2-1/2 + outerProfile (x-a) +
    (1-x)*outerKappa (y-b) - outerProfile (1-a)*topTailDerivative s (1-x) +
    outerProfile (1-b)*(topTailDerivative s (1-y)-s*outerProfile (1-y)/outerPrimitive s) at hF
  have hU₁ := hband (t:=1-x) ⟨by linarith,by linarith⟩
  have hU₂ := hband (t:=1-y) ⟨by linarith,by linarith⟩
  have hV₁ := hband (t:=1-a) ⟨by linarith,by linarith⟩
  have hV₂ := hband (t:=1-b) ⟨by linarith,by linarith⟩
  have hE₁ := hband (t:=x-a) ⟨by linarith,by linarith⟩
  have hE₂ := hband (t:=y-b) ⟨by linarith,by linarith⟩
  have hpartial := top_entry_profile (s:=s) (u₁:=1-x) (u₂:=1-y)
    (v₁:=1-a) (v₂:=1-b) hs' hS' (by linarith) (by linarith) (by dsimp [s]; ring)
    (by linarith) (by linarith) (by linarith)
  rw [show 1-a-(1-x) = x-a by ring, show 1-b-(1-y) = y-b by ring] at hpartial
  rw [hF]
  simp only [topTailDerivative,tail,hAtS.1,hAtS.2.1,hU₁.2.1,hU₂.1,hU₂.2.1,hV₁.1,
    hV₂.1,hE₁.1,hE₂.2.2]
  unfold topBeta topBracket at hpartial
  linarith only [hpartial]

/-- Once the level primitive has reached its plateau, the tail integral is
bounded by the rectangle of height P(u) on the remaining band. -/
theorem plateau_beta_nonpos {s u : ℝ} (hs : 1/3 ≤ s) (hu : 0 ≤ u) :
    topTailDerivative s u - s*outerProfile u/outerPrimitive s ≤ 0 := by
  rw [topTailDerivative, profile_zero_on_plateau hs, mul_zero,zero_div,add_zero,
    tail,primitive_plateau hs]
  by_cases h : 1/3 ≤ u
  · rw [primitive_plateau h,profile_zero_on_plateau h]
    norm_num
  have hU : u ≤ 1/3 := (lt_of_not_ge h).le
  have hP := outerProfile_nonneg hu
  have hm : Antitone outerProfile := antitone_of_hasDerivAt_nonpos hasDerivAt_outerProfile
    profileSlope_nonpos
  have hc : Continuous outerProfile := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_outerProfile x).continuousAt)
  have hind := intervalIntegral.integral_mono_on (μ:=volume) hU (hc.intervalIntegrable ..)
    (intervalIntegrable_const (b:=1/3) (c:=outerProfile u)) (fun x (hx : x ∈ Icc u (1/3:ℝ)) =>
      hm hx.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_outerPrimitive x)
      (hc.intervalIntegrable ..), primitive_plateau (le_refl (1/3:ℝ))] at hind
  nlinarith only [hind, mul_nonneg hP (show 0 ≤ s-(1/3-u) by linarith)]

/-- A tie-ended row for 1 < x+y ≤ 5/3.  The field is evaluated at the
physical tie point and the two endpoint coordinates may lie on square edges. -/
theorem field_top_tie (w : ℝ → ℝ) {x y a b : ℝ}
    (hx : x ≤ 1) (hy : y ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hs : 1 < x+y) (hS : x+y ≤ 5/3) (hL : a+b = x+y) (hband : |x-a| ≤ 1/3) :
    0 ≤ 3/2*a - (field w (x,y) (a,b)).1 := by
  let s := 2-(x+y)
  have hs' : 1/3 ≤ s := by dsimp [s]; linarith
  have hρ : 1/3 ≤ rho (a,b) := by dsimp [rho,sumValue]; linarith
  have hF := top_field_first (h:=(x,y)) (l:=(a,b)) w (by simpa [sumValue] using hs)
    (by dsimp [sumValue]; linarith) hρ
  have hBr : topTailDerivative s (1-x) = tail s (1-x) := by
    rw [topTailDerivative,profile_zero_on_plateau hs',mul_zero,zero_div,add_zero]
  change (field w (x,y) (a,b)).1 = 3*x/2-1/2 + outerProfile (x-a) +
    (1-x)*outerKappa (y-b) - outerProfile (1-a)*topTailDerivative s (1-x) +
    outerProfile (1-b)*(topTailDerivative s (1-y)-s*outerProfile (1-y)/outerPrimitive s) at hF
  rw [hF,hBr]
  have hψ := (band_signs (abs_le.mp hband).1 (abs_le.mp hband).2).2.1
  rw [← (outer_on_band (abs_le.mp hband).1 (abs_le.mp hband).2).1] at hψ
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (profileSlope_nonpos (y-b))
  have ht := tail_nonneg (primitive_pos (s:=s) (by linarith)) (sub_nonneg.mpr hx)
    (show 1-x ≤ s by dsimp [s]; linarith)
  have h₂ := mul_nonneg (outerProfile_nonneg (sub_nonneg.mpr ha)) ht
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (outerProfile_nonneg (sub_nonneg.mpr hb))
    (plateau_beta_nonpos hs' (sub_nonneg.mpr hy))
  linarith only [hψ,h₁,h₂,h₃]

end
end
end ShiftedAuction.Rows
