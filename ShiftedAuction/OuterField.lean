module
public import ShiftedAuction.OuterFloor
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The stream in §§4–5, with its separate top-block correction. At a winner-level
knot the normal trace is computed on each incident piece. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section

def tail (s t : ℝ) := 1 - outerPrimitive t / outerPrimitive s
def radial (s p : ℝ) := (1-s)*(s-p)/(2*s)
def strip (s p x : ℝ) := (1-s+p)*outerProfile (p-x) -
  outerProfile (s-x)*tail s (s-p) + (1-s)*outerProfile x*tail s p
def top (s p x : ℝ) := (1-s+p)*outerProfile (p-x) -
  (2-s)*outerProfile (1-x)*tail (2-s) (1-p)

def alpha (weight : ℝ → ℝ) (s p x : ℝ) : ℝ :=
  if s ≤ 1/5 then (1-weight s)*radial s p + weight s*strip s p x
  else if s ≤ 1 then strip s p x else top s p x

def sumValue (h : ℝ × ℝ) := h.1+h.2
def rho (l : ℝ × ℝ) := 2-sumValue l
def correctionWeight (r : ℝ) := (1-3*r)*(1+r)

def correction (h l : ℝ × ℝ) : ℝ :=
  let r := rho l
  let u := (1-h.1)/r
  let v := (1-h.2)/r
  let B := (1-l.1)/r
  let d := B-1/2
  3/7*r^2*u*v*(-9*d-2*(6*d^2-1/2)*(d+(1-B)*u-B*v))

def stream (weight : ℝ → ℝ) (h l : ℝ × ℝ) : ℝ :=
  let s := sumValue h
  if rho l < 1/3 then
    top s h.1 l.1 - top s h.2 l.2 + correctionWeight (rho l)*correction h l
  else alpha weight s h.1 l.1 - alpha weight s h.2 l.2

def field (weight : ℝ → ℝ) (h l : ℝ × ℝ) : ℝ × ℝ :=
  (3*h.1/2-1/2 - deriv (fun y => stream weight (h.1,y) l) h.2,
   3*h.2/2-1/2 + deriv (fun x => stream weight (x,h.2) l) h.1)

theorem profile_mirror (x : ℝ) : outerProfile x + outerProfile (-x) = 1/2 := by
  by_cases hlo : x < -(1:ℝ)/3
  · have hneg : 1/3 < -x := by linarith
    simp only [outerProfile, if_pos hlo, if_neg (show ¬ -x < -(1:ℝ)/3 by linarith),
      if_neg (not_le.mpr hneg), add_zero]
  by_cases hhi : 1/3 < x
  · simp only [outerProfile, if_neg hlo, if_neg (not_le.mpr hhi),
      if_pos (show -x < -(1:ℝ)/3 by linarith), zero_add]
  rcases eq_or_lt_of_le (le_of_not_gt hlo) with he | _
  · subst x
    norm_num [outerProfile,bandProfile]
  have hx : -x ≤ 1/3 := by linarith
  have hx' : ¬ -x < -(1:ℝ)/3 := by linarith
  simp only [outerProfile, if_neg hlo, if_pos (le_of_not_gt hhi), if_neg hx', if_pos hx,
    bandProfile]
  ring

@[simp] theorem tail_zero (s : ℝ) : tail s 0 = 1 := by
  norm_num [tail, outerPrimitive, bandPrimitive]

theorem tail_end {s : ℝ} (h : outerPrimitive s ≠ 0) : tail s s = 0 := by simp [tail,h]

theorem strip_left {s : ℝ} (hs : outerPrimitive s ≠ 0) (x : ℝ) :
    strip s 0 x = (1-s)/2 := by
  simp only [strip, add_zero, zero_sub, sub_zero, tail_end hs, mul_zero, sub_zero,
    tail_zero, mul_one]
  linarith only [congrArg (fun v : ℝ => (1-s)*v) (profile_mirror x)]

theorem strip_right {s : ℝ} (hs : outerPrimitive s ≠ 0) (x : ℝ) :
    strip s s x = 0 := by simp [strip,tail_end hs]

theorem top_right (s x : ℝ) : top s 1 x = 0 := by
  simp only [top, sub_self, tail_zero, mul_one]
  ring

theorem top_left {s : ℝ} (hs : outerPrimitive (2-s) ≠ 0) (x : ℝ) :
    top s (s-1) x = 0 := by
  rw [top, show 1-(s-1)=2-s by ring, tail_end hs]
  ring

theorem strip_top_match (p x : ℝ) : strip 1 p x = top 1 p x := by norm_num [strip,top]

@[simp] theorem correctionWeight_at_third : correctionWeight (1/3) = 0 := by
  norm_num [correctionWeight]

theorem correction_axes (l : ℝ × ℝ) (x : ℝ) :
    correction (1,x) l = 0 ∧ correction (x,1) l = 0 := by simp [correction]

theorem correction_mirror (h l : ℝ × ℝ) (hr : rho l ≠ 0) :
    correction h.swap l.swap = -correction h l := by
  have hr' : rho l.swap = rho l := by simp [rho,sumValue,add_comm]
  have hB : (1-l.2)/rho l = 1-(1-l.1)/rho l := by
    field_simp
    simp [rho,sumValue]
    <;> ring
  simp only [correction, hr', Prod.fst_swap, Prod.snd_swap, hB]
  ring

theorem stream_mirror (w : ℝ → ℝ) (h l : ℝ × ℝ) (hr : rho l ≠ 0) :
    stream w h.swap l.swap = -stream w h l := by
  have hs : sumValue h.swap = sumValue h := by simp [sumValue,add_comm]
  have hρ : rho l.swap = rho l := by simp [rho,sumValue,add_comm]
  simp only [stream, hs, hρ, correction_mirror h l hr, Prod.fst_swap, Prod.snd_swap]
  split <;> ring

end
end
end ShiftedAuction.OuterField
