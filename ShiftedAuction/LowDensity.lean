module

public import ShiftedAuction.OuterFloor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The low-level strip density

On the full domain `0 < s ≤ 1/3`, every argument in the strip formula
belongs to the polynomial band of the profile. Clearing `I(s)^2` gives
a polynomial on a three-dimensional box after writing `p = r*s` and
`x = t*s`.
-/

namespace ShiftedAuction

@[expose] public section

noncomputable section

/-- The polynomial values of -P' and P'' on the band [-1/3,1/3]. -/
def bandSlopeMagnitude (v : ℝ) : ℝ := (9/64)*(1-9*v^2)*(9-45*v^2)

def bandSecond (v : ℝ) : ℝ := (81/16)*v*(7-45*v^2)

def bandTail (s v : ℝ) : ℝ := 1 - bandPrimitive v / bandPrimitive s

theorem hasDerivAt_bandProfile (v : ℝ) :
    HasDerivAt bandProfile (-bandSlopeMagnitude v) v := by
  have hy := (hasDerivAt_id v).const_mul (3:ℝ)
  have h := (((hasDerivAt_const v (16:ℝ)).sub (hy.const_mul 27)).add
      ((hy.pow 3).const_mul 14) |>.sub ((hy.pow 5).const_mul 3)).div_const 64
  convert h using 1
  · rfl
  · simp [bandSlopeMagnitude]
    ring

theorem hasDerivAt_bandPrimitive (v : ℝ) :
    HasDerivAt bandPrimitive (bandProfile v) v := by
  have hy := (hasDerivAt_id v).const_mul (3:ℝ)
  have hj := ((hasDerivAt_const v (32:ℝ)).sub (hy.const_mul 27)).add
    ((hy.pow 3).const_mul 7) |>.sub (hy.pow 5)
  convert (hy.mul hj).div_const 384 using 1
  · rfl
  · simp [bandProfile]
    ring

theorem integral_bandProfile (s : ℝ) : (∫ t in 0..s, bandProfile t) = bandPrimitive s := by
  have hc : Continuous bandProfile := continuous_iff_continuousAt.mpr
    (fun v => (hasDerivAt_bandProfile v).continuousAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun v _ => hasDerivAt_bandPrimitive v) (hc.intervalIntegrable _ _)
  simpa [show bandPrimitive 0 = 0 by norm_num [bandPrimitive]] using h

theorem hasDerivAt_bandSlopeMagnitude (v : ℝ) :
    HasDerivAt bandSlopeMagnitude (-bandSecond v) v := by
  have hv := (hasDerivAt_id v).pow 2
  have h := (((hv.const_mul 9).const_sub 1).const_mul (9/64:ℝ)).mul
      ((hv.const_mul 45).const_sub 9)
  convert h using 1
  · rfl
  · simp [bandSecond]
    ring

/-- The mixed derivative Φ_D as displayed in the derivative table of the manuscript. -/
def stripDensity (s p x : ℝ) : ℝ :=
  -bandSlopeMagnitude (p-x) + bandSecond (s-x) * bandTail s (s-p)
  + bandSlopeMagnitude (s-x) *
      (bandProfile (s-p) - bandProfile s / bandPrimitive s * bandPrimitive (s-p)) / bandPrimitive s
  + bandSlopeMagnitude x *
      (bandTail s p - (1-s) * bandProfile s / bandPrimitive s * bandPrimitive p / bandPrimitive s)

private def densityNumerator (s p x : ℝ) : ℝ :=
  (3/2 - bandSlopeMagnitude (p-x)) * bandPrimitive s ^ 2
  + bandSecond (s-x) * (bandPrimitive s - bandPrimitive (s-p)) * bandPrimitive s
  + bandSlopeMagnitude x * (bandPrimitive s - bandPrimitive p) * bandPrimitive s
  + bandSlopeMagnitude (s-x) * (bandProfile (s-p) * bandPrimitive s - bandProfile s * bandPrimitive (s-p))
  - bandSlopeMagnitude x * (1-s) * bandProfile s * bandPrimitive p

theorem bandPrimitive_pos_small {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/3) :
    0 < bandPrimitive s := by
  unfold bandPrimitive
  have hy : 3*s ≤ 1 := by linarith
  have h2 : (3*s)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1+3*s by linarith)]
  have h3 : 0 ≤ (3*s)^3 := by positivity
  have hJ : 0 < 32 - 27*(3*s) + 7*(3*s)^3 - (3*s)^5 := by
    nlinarith [mul_nonneg h3 (show 0 ≤ 7-(3*s)^2 by linarith)]
  positivity

private theorem density_identity {s p x : ℝ} (h : bandPrimitive s ≠ 0) :
    (stripDensity s p x + 3/2) * bandPrimitive s ^ 2 = densityNumerator s p x := by
  unfold stripDensity bandTail densityNumerator
  field_simp [h]
  ring

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 30000 in
private theorem density_homogeneous (a b r u t v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hu : 0 ≤ u) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hab : 0 < a+b) (hru : 0 < r+u) (htv : 0 < t+v) :
    let s := a / (3*(a+b))
    0 ≤ densityNumerator s ((r/(r+u))*s) ((t/(t+v))*s) := by
  dsimp [densityNumerator, bandPrimitive, bandProfile, bandSlopeMagnitude, bandSecond]
  field_simp
  ring_nf
  positivity

/-- Lemma PD: the low-level deficit is bounded below on the full three-variable domain. -/
theorem stripDensity_floor {s p x : ℝ} (hs : 0 < s) (hs' : s ≤ 1/3)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hx : 0 ≤ x) (hx' : x ≤ s) :
    -(3/2) ≤ stripDensity s p x := by
  have h := density_homogeneous (3*s) (1-3*s) p (s-p) x (s-x)
    (by positivity) (by linarith) hp (by linarith) hx (by linarith)
    (by linarith) (by linarith) (by linarith)
  simp only [add_sub_cancel] at h
  rw [show 3*s/(3*1) = s by ring] at h
  rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne'] at h
  have hi := bandPrimitive_pos_small hs hs'
  rw [← density_identity hi.ne'] at h
  have hn := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hi)).mp h
  linarith

/-- E_x, the derivative in the loser coordinate of the difference
between the strip member and the radial member. -/
def stripWeightDerivative (s p x : ℝ) : ℝ :=
  (1-s+p)*bandSlopeMagnitude (p-x) - bandSlopeMagnitude (s-x)*bandTail s (s-p)
    - (1-s)*bandSlopeMagnitude x*bandTail s p

/-- The strip member of the level lift on the polynomial band. -/
def stripMember (s p x : ℝ) : ℝ :=
  (1-s+p)*bandProfile (p-x) - bandProfile (s-x)*bandTail s (s-p)
    + (1-s)*bandProfile x*bandTail s p

theorem hasDerivAt_stripMember_loser (s p x : ℝ) :
    HasDerivAt (stripMember s p) (stripWeightDerivative s p x) x := by
  have hp := (hasDerivAt_bandProfile (p-x)).comp x ((hasDerivAt_id x).const_sub p)
  have hq := (hasDerivAt_bandProfile (s-x)).comp x ((hasDerivAt_id x).const_sub s)
  have h := ((hp.const_mul (1-s+p)).sub (hq.mul_const (bandTail s (s-p)))).add
    (((hasDerivAt_bandProfile x).const_mul (1-s)).mul_const (bandTail s p))
  convert h using 1
  · rfl
  · simp [stripWeightDerivative]
    ring

/-- In the polynomial band Φ_D is precisely the derivative in the level
of E_x, the entry that multiplies the slope of the mixing weight. -/
theorem hasDerivAt_stripWeightDerivative {s p x : ℝ} (hi : bandPrimitive s ≠ 0) :
    HasDerivAt (fun z => stripWeightDerivative z p x) (stripDensity s p x) s := by
  have hI := hasDerivAt_bandPrimitive s
  have hIp := (hasDerivAt_bandPrimitive (s-p)).comp s ((hasDerivAt_id s).sub_const p)
  have hQ := (hIp.div hI hi).const_sub 1
  have hq := ((hasDerivAt_const s (bandPrimitive p)).div hI hi).const_sub 1
  have hk := (hasDerivAt_bandSlopeMagnitude (s-x)).comp s ((hasDerivAt_id s).sub_const x)
  have hf := (((hasDerivAt_id s).const_sub 1).add_const p).mul_const (bandSlopeMagnitude (p-x))
  have h := (hf.sub (hk.mul hQ)).sub ((((hasDerivAt_id s).const_sub 1).mul_const
    (bandSlopeMagnitude x)).mul hq)
  convert h using 1
  · rfl
  · simp [stripDensity, bandTail]
    field_simp [hi]
    ring

private def weightDerivativeNumerator (s p x : ℝ) : ℝ :=
  (1-s+p)*bandSlopeMagnitude (p-x)*bandPrimitive s
    - bandSlopeMagnitude (s-x)*(bandPrimitive s - bandPrimitive (s-p))
    - (1-s)*bandSlopeMagnitude x*(bandPrimitive s - bandPrimitive p)

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 30000 in
private theorem weightDerivative_homogeneous (a b r u t v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hu : 0 ≤ u) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hab : 0 < a+b) (hru : 0 < r+u) (htv : 0 < t+v) :
    let s := (a/8+b/5)/(a+b)
    0 ≤ weightDerivativeNumerator s ((r/(r+u))*s) ((t/(t+v))*s) := by
  dsimp [weightDerivativeNumerator, bandPrimitive, bandSlopeMagnitude]
  field_simp
  ring_nf
  positivity

theorem stripWeightDerivative_nonneg {s p x : ℝ} (hs : 1/8 ≤ s) (hs' : s ≤ 1/5)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hx : 0 ≤ x) (hx' : x ≤ s) :
    0 ≤ stripWeightDerivative s p x := by
  have hspos : 0 < s := by linarith
  have h := weightDerivative_homogeneous (1/5-s) (s-1/8) p (s-p) x (s-x)
    (by linarith) (by linarith) hp (by linarith) hx (by linarith)
    (by linarith) (by linarith) (by linarith)
  dsimp only at h
  have hlevel : ((1/5-s)/8 + (s-1/8)/5) / (1/5-s+(s-1/8)) = s := by
    rw [show 1/5-s+(s-1/8) = 3/40 by ring]
    ring
  rw [hlevel] at h
  simp only [add_sub_cancel, div_mul_cancel₀ _ hspos.ne'] at h
  have hi := bandPrimitive_pos_small hspos (by linarith)
  have hIdentity : stripWeightDerivative s p x * bandPrimitive s =
      weightDerivativeNumerator s p x := by
    unfold stripWeightDerivative weightDerivativeNumerator bandTail
    field_simp [hi.ne']
  rw [← hIdentity] at h
  exact (mul_nonneg_iff_of_pos_right hi).mp h

/-- The pure row deficit on a transition interval with increasing weight. -/
theorem strip_row_density_nonneg {s p x w dw : ℝ} (hs : 1/8 ≤ s) (hs' : s ≤ 1/5)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hx : 0 ≤ x) (hx' : x ≤ s)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hd : 0 ≤ dw) :
    0 ≤ 3/2 + w*stripDensity s p x + dw*stripWeightDerivative s p x := by
  have hPhi := stripDensity_floor (by linarith : 0<s) (by linarith) hp hp' hx hx'
  have hEx := stripWeightDerivative_nonneg hs hs' hp hp' hx hx'
  nlinarith only [mul_nonneg hd hEx, mul_nonneg hw (sub_nonneg.mpr hPhi), hw']

/-- The actual exponential transition at the reserve interface has a
nonnegative row deficit, including its one-sided endpoint values. -/
theorem interface_row_density_nonneg {s p x : ℝ}
    (hz : interfaceLevel ≤ s) (hs' : s ≤ 11/80)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hx : 0 ≤ x) (hx' : x ≤ s) :
    0 ≤ 3/2 + interfaceWeight s * stripDensity s p x +
      deriv interfaceWeight s * stripWeightDerivative s p x := by
  have hs := interfaceLevel_bounds.1.le.trans hz
  have hspos : 0 < s := by linarith
  have hw : interfaceWeight s ≤ 1 := by
    unfold interfaceWeight
    linarith [Real.exp_pos ((1 / s^2 - interfaceInv^2)/26)]
  apply strip_row_density_nonneg hs (by linarith) hp hp' hx hx'
    (interfaceWeight_nonneg hz) hw
  rw [(hasDerivAt_interfaceWeight hspos.ne').deriv]
  exact div_nonneg (sub_nonneg.mpr hw) (by positivity)

end

end

end ShiftedAuction
