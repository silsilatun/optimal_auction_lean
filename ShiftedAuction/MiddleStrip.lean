module

public import ShiftedAuction.RegularProfile
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The mixed derivatives that give the row and column deficits in Appendix II.
The row derivative is taken first in the losing coordinate, then in the winner's
total value. Interchanging the items gives the column formula. -/

namespace ShiftedAuction.OuterField

@[expose] public section
noncomputable section

open Set Filter Topology

theorem profileSlope_nonpos (x : ℝ) : outerKappa x ≤ 0 := by
  unfold outerKappa
  split_ifs with hx
  · obtain ⟨hlo,hhi⟩ := abs_le.mp hx
    have hsq : (3*x)^2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ x+1/3 by linarith)]
    have h := mul_nonneg (show 0 ≤ 1-(3*x)^2 by linarith)
      (show 0 ≤ 9-5*(3*x)^2 by linarith)
    nlinarith only [h]
  · exact le_rfl

theorem primitive_mono : MonotoneOn outerPrimitive (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (hasDerivAt_outerPrimitive x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_outerPrimitive x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hasDerivAt_outerPrimitive x).deriv]
  exact outerProfile_nonneg (interior_subset hx)

theorem tail_nonneg {s u : ℝ} (hi : 0 < outerPrimitive s) (hu : 0 ≤ u) (hus : u ≤ s) :
    0 ≤ tail s u := by
  unfold tail
  exact sub_nonneg.mpr ((div_le_one hi).mpr (primitive_mono hu (hu.trans hus) hus))

theorem primitive_pos {s : ℝ} (hs : 0 < s) : 0 < outerPrimitive s := by
  unfold outerPrimitive
  rw [if_neg (show ¬s < -(1:ℝ)/3 by linarith)]
  split_ifs with h
  · exact bandPrimitive_pos_small hs h
  · norm_num

theorem primitive_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ outerPrimitive u := by
  rcases hu.eq_or_lt with rfl | h
  · norm_num [outerPrimitive,bandPrimitive]
  · exact (primitive_pos h).le

/-- The second derivative on the nonnegative half-line, on either open piece. -/
def profileSecond (x : ℝ) : ℝ := if x ≤ 1/3 then bandSecond x else 0

theorem hasDerivAt_profileSlope {x : ℝ} (hx : 0 ≤ x) (hcut : x ≠ 1/3) :
    HasDerivAt outerKappa (profileSecond x) x := by
  rcases lt_or_gt_of_ne hcut with h | h
  · rw [profileSecond, if_pos h.le]
    have hd := (hasDerivAt_bandSlopeMagnitude x).neg
    rw [neg_neg] at hd
    apply hd.congr_of_eventuallyEq
    have hmin : -(1/3:ℝ) < x := by linarith
    filter_upwards [lt_mem_nhds hmin, gt_mem_nhds h] with y hy hy'
    rw [outerKappa, if_pos (abs_le.mpr ⟨hy.le,hy'.le⟩)]
    simp only [Pi.neg_apply]
    unfold bandSlopeMagnitude
    ring
  · rw [profileSecond, if_neg h.not_ge]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    rw [outerKappa, if_neg (fun ha => hy.not_ge (abs_le.mp ha).2)]

theorem profileSecond_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ profileSecond x := by
  unfold profileSecond
  split_ifs with h
  · have h2 : x^2 ≤ 1/9 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1/3+x by linarith)]
    unfold bandSecond
    exact mul_nonneg (by positivity) (by linarith)
  · exact le_rfl

def stripLoserDerivative (s p x : ℝ) : ℝ :=
  -(1-s+p)*outerKappa (p-x) + outerKappa (s-x)*tail s (s-p)
    + (1-s)*outerKappa x*tail s p

theorem hasDerivAt_strip_loser (s p x : ℝ) :
    HasDerivAt (strip s p) (stripLoserDerivative s p x) x := by
  have hp := (hasDerivAt_outerProfile (p-x)).comp x ((hasDerivAt_id x).const_sub p)
  have hq := (hasDerivAt_outerProfile (s-x)).comp x ((hasDerivAt_id x).const_sub s)
  have h := ((hp.const_mul (1-s+p)).sub (hq.mul_const (tail s (s-p)))).add
    (((hasDerivAt_outerProfile x).const_mul (1-s)).mul_const (tail s p))
  convert h using 1
  · rfl
  · simp [stripLoserDerivative]
    ring

theorem profile_zero_on_plateau {s : ℝ} (hs : 1/3 ≤ s) : outerProfile s = 0 := by
  rcases hs.eq_or_lt with rfl | h
  · norm_num [outerProfile,bandProfile]
  · rw [outerProfile,ite_eq_right (show ¬s < -(1:ℝ)/3 by linarith),ite_eq_right h.not_ge]

/-- The actual mixed derivative of the strip, away from the line s−x = 1/3. -/
def middleMixed (s p x : ℝ) : ℝ :=
  outerKappa (p-x) + profileSecond (s-x)*tail s (s-p)
    - outerKappa (s-x)*outerProfile (s-p)/outerPrimitive s
    - outerKappa x*tail s p

theorem hasDerivAt_strip_middle {s p x : ℝ} (hs : 1/3 ≤ s) (hx : x ≤ s)
    (hcut : s-x ≠ 1/3) :
    HasDerivAt (fun z => stripLoserDerivative z p x) (middleMixed s p x) s := by
  have hi := (primitive_pos (by linarith : 0 < s)).ne'
  have hI := hasDerivAt_outerPrimitive s
  have hIp := (hasDerivAt_outerPrimitive (s-p)).comp s ((hasDerivAt_id s).sub_const p)
  have hQ := (hIp.div hI hi).const_sub 1
  have hq := ((hasDerivAt_const s (outerPrimitive p)).div hI hi).const_sub 1
  have hk := (hasDerivAt_profileSlope (sub_nonneg.mpr hx) hcut).comp s
    ((hasDerivAt_id s).sub_const x)
  have hf := (((hasDerivAt_id s).const_sub 1).add_const p).neg.mul_const (outerKappa (p-x))
  have h := (hf.add (hk.mul hQ)).add
    (((hasDerivAt_id s).const_sub 1).mul_const (outerKappa x) |>.mul hq)
  convert h using 1
  · rfl
  · simp [middleMixed,tail,profile_zero_on_plateau hs]
    field_simp [hi]
    <;> ring

theorem middle_row_deficit {s p x : ℝ} (hs : 1/3 ≤ s)
    (hp : 0 ≤ p) (hps : p ≤ s) (hxs : x ≤ s) :
    15/64 ≤ 3/2 + middleMixed s p x := by
  have hi := primitive_pos (by linarith : 0 < s)
  have h₁ := mul_nonneg (profileSecond_nonneg (sub_nonneg.mpr hxs))
    (tail_nonneg hi (sub_nonneg.mpr hps) (by linarith : s-p ≤ s))
  have h₂ := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (profileSlope_nonpos (s-x))
      (outerProfile_nonneg (sub_nonneg.mpr hps))) hi.le
  have h₃ := mul_nonpos_of_nonpos_of_nonneg (profileSlope_nonpos x) (tail_nonneg hi hp hps)
  unfold middleMixed
  linarith only [outerKappa_floor (p-x),h₁,h₂,h₃]

def topLoserDerivative (s p x : ℝ) : ℝ :=
  -(1-s+p)*outerKappa (p-x) + (2-s)*outerKappa (1-x)*tail (2-s) (1-p)

theorem hasDerivAt_top_loser (s p x : ℝ) :
    HasDerivAt (top s p) (topLoserDerivative s p x) x := by
  have hp := (hasDerivAt_outerProfile (p-x)).comp x ((hasDerivAt_id x).const_sub p)
  have hu := (hasDerivAt_outerProfile (1-x)).comp x ((hasDerivAt_id x).const_sub 1)
  have h := (hp.const_mul (1-s+p)).sub
    ((hu.const_mul (2-s)).mul_const (tail (2-s) (1-p)))
  convert h using 1
  · rfl
  · simp [topLoserDerivative]
    ring

def topTailDerivative (σ u : ℝ) : ℝ :=
  tail σ u + σ*outerPrimitive u*outerProfile σ/(outerPrimitive σ)^2

theorem hasDerivAt_top_mixed {s p x : ℝ} (hs : s < 2) :
    HasDerivAt (fun z => topLoserDerivative z p x)
      (outerKappa (p-x) - outerKappa (1-x)*topTailDerivative (2-s) (1-p)) s := by
  have hi := (primitive_pos (sub_pos.mpr hs)).ne'
  have hσ := (hasDerivAt_id s).const_sub 2
  have hI := (hasDerivAt_outerPrimitive (2-s)).comp s hσ
  have hq := ((hasDerivAt_const s (outerPrimitive (1-p))).div hI hi).const_sub 1
  have hf := (((hasDerivAt_id s).const_sub 1).add_const p).neg.mul_const (outerKappa (p-x))
  have h := hf.add ((hσ.mul_const (outerKappa (1-x))).mul hq)
  convert h using 1
  · rfl
  · simp [topTailDerivative,tail]
    field_simp [hi]
    <;> ring

theorem top_row_deficit {s p x : ℝ} (hs : s < 2) (hp : p ≤ 1) (hps : s-1 ≤ p) :
    15/64 ≤ 3/2 + (outerKappa (p-x) - outerKappa (1-x)*topTailDerivative (2-s) (1-p)) := by
  have hσ := sub_pos.mpr hs
  have hu := sub_nonneg.mpr hp
  have htail := tail_nonneg (primitive_pos hσ) hu (by linarith : 1-p ≤ 2-s)
  have hB : 0 ≤ topTailDerivative (2-s) (1-p) :=
    add_nonneg htail (div_nonneg (mul_nonneg (mul_nonneg hσ.le (primitive_nonneg hu))
      (outerProfile_nonneg hσ.le)) (sq_nonneg _))
  have h := mul_nonpos_of_nonpos_of_nonneg (profileSlope_nonpos (1-x)) hB
  linarith only [outerKappa_floor (p-x),h]

end
end
end ShiftedAuction.OuterField
