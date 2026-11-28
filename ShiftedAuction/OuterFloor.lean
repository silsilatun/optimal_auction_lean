module

public import ShiftedAuction.Threshold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # The component estimate outside the reserve corner

On tie-ended rows the outer component is bounded below by the negative
of a weighted average of `1 / s` and `rowBound s`. Here the profile, its
primitive, and the actual interpolating weights are substituted into that
average. The four rational intervals are those of Section 7.
-/

namespace ShiftedAuction

@[expose] public section

noncomputable section

/-- The quintic profile in the transition band, in the variable `y = 3s`. -/
def bandProfile (s : ℝ) : ℝ :=
  (16 - 27*(3*s) + 14*(3*s)^3 - 3*(3*s)^5) / 64

/-- Its primitive from the origin, on the transition band. -/
def bandPrimitive (s : ℝ) : ℝ :=
  (3*s) * (32 - 27*(3*s) + 7*(3*s)^3 - (3*s)^5) / 384

/-- Complete profile and its primitive, including both constant tails. -/
def outerProfile (s : ℝ) : ℝ :=
  if s < -1/3 then 1/2 else if s ≤ 1/3 then bandProfile s else 0

def outerPrimitive (s : ℝ) : ℝ :=
  if s < -1/3 then s/2 + 11/384 else if s ≤ 1/3 then bandPrimitive s else 11/384

def rowBound (s : ℝ) : ℝ :=
  1/2 + (2-s) * (81/64 + (1/16 + outerProfile s ^ 2) / outerPrimitive s)

/-- Linear interpolation through the seven knots of the must-sell certificate. -/
def tableWeight (s : ℝ) : ℝ :=
  if s ≤ 1/8 then 0
  else if s ≤ 11/80 then (257/10)*(s-1/8)
  else if s ≤ 3/20 then 257/800 + (37/2)*(s-11/80)
  else if s ≤ 13/80 then 221/400 + (27/2)*(s-3/20)
  else if s ≤ 7/40 then 577/800 + (99/10)*(s-13/80)
  else if s ≤ 19/100 then 169/200 + (27/4)*(s-7/40)
  else if s ≤ 1/5 then 757/800 + (43/8)*(s-19/100)
  else 1

def outerWeight (s : ℝ) : ℝ :=
  if s < 11/80 then interfaceWeight s else tableWeight s

def weightedRowBound (s : ℝ) : ℝ :=
  (1 - outerWeight s) / s + outerWeight s * rowBound s

theorem weight_matches_table : interfaceWeight (11/80) = tableWeight (11/80) := by
  rw [interfaceWeight_at_upper]
  norm_num [tableWeight]

theorem tableWeight_bounds (s : ℝ) : 0 ≤ tableWeight s ∧ tableWeight s ≤ 1 := by
  unfold tableWeight
  split_ifs <;> constructor <;> linarith

private theorem tableWeight_slope_bound {s : ℝ} (hs : 1/8 ≤ s) :
    tableWeight s ≤ 26*(s - 1/8) := by
  unfold tableWeight
  split_ifs <;> linarith

private theorem tableWeight_middle_bound {s : ℝ} (hs : s ≤ 7/40) :
    tableWeight s ≤ 7/8 := by
  unfold tableWeight
  split_ifs <;> linarith

/-- Parameterizing the closed interval by `(a+b*t)/(1+t)` turns a
polynomial sign test into positivity of its coefficients on the half line.
The right endpoint is checked separately. -/
theorem interval_of_halfline {a b s : ℝ} {P : ℝ → Prop} (has : a ≤ s)
    (hsb : s ≤ b) (hend : P b) (h : ∀ t : ℝ, 0 ≤ t → P ((a+b*t)/(1+t))) : P s := by
  rcases hsb.eq_or_lt with rfl | hlt
  · exact hend
  · let t := (s-a)/(b-s)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr has) (sub_nonneg.mpr hlt.le)
    have he : (a + b*t) / (1+t) = s := by
      apply (div_eq_iff (show 1+t ≠ 0 by linarith)).mpr
      dsimp [t]
      field_simp [sub_ne_zero.mpr hlt.ne']
      ring
    simpa only [he] using h t ht

/-- Multiplying `rowBound` by the primitive removes its denominator. -/
private def bandNumerator (s : ℝ) : ℝ :=
  bandPrimitive s / 2 + (2-s) *
    (81 * bandPrimitive s / 64 + 1/16 + bandProfile s ^ 2)

set_option maxHeartbeats 2000000 in
private theorem band_positive {s : ℝ} (ha : 1/8 ≤ s) (hb : s ≤ 1/3) :
    0 < bandPrimitive s := by
  apply interval_of_halfline (P := fun x => 0 < bandPrimitive x) ha hb
  · norm_num [bandPrimitive]
  · intro t ht
    dsimp [bandPrimitive]
    field_simp
    ring_nf
    positivity

private theorem band_identity {s : ℝ} (ha : 1/8 ≤ s) (hb : s ≤ 1/3) :
    rowBound s * bandPrimitive s = bandNumerator s := by
  have hp := band_positive ha hb
  have hl : ¬ s < -(1:ℝ)/3 := by linarith
  simp only [rowBound, outerProfile, outerPrimitive, ite_eq_right hl, ite_eq_left hb, bandNumerator]
  field_simp [hp.ne']
  ring

set_option maxHeartbeats 2000000 in
private theorem band_first {s : ℝ} (ha : 1/8 ≤ s) (hb : s ≤ 11/80) :
    0 < (6/5) * bandPrimitive s - s * bandNumerator s := by
  apply interval_of_halfline (P := fun x => 0 < (6/5)*bandPrimitive x - x*bandNumerator x) ha hb
  · norm_num [bandPrimitive, bandNumerator, bandProfile]
  · intro t ht
    dsimp [bandNumerator, bandPrimitive, bandProfile]
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 2000000 in
private theorem band_second {s : ℝ} (ha : 11/80 ≤ s) (hb : s ≤ 5/32) :
    0 < (127/100) * bandPrimitive s - s * bandNumerator s := by
  apply interval_of_halfline (P := fun x => 0 < (127/100)*bandPrimitive x - x*bandNumerator x) ha hb
  · norm_num [bandPrimitive, bandNumerator, bandProfile]
  · intro t ht
    dsimp [bandNumerator, bandPrimitive, bandProfile]
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 2000000 in
private theorem band_third {s : ℝ} (ha : 5/32 ≤ s) (hb : s ≤ 7/40) :
    0 < 8 * bandPrimitive s - bandNumerator s := by
  apply interval_of_halfline (P := fun x => 0 < 8*bandPrimitive x - bandNumerator x) ha hb
  · norm_num [bandPrimitive, bandNumerator, bandProfile]
  · intro t ht
    dsimp [bandNumerator, bandPrimitive, bandProfile]
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 2000000 in
private theorem band_fourth {s : ℝ} (ha : 7/40 ≤ s) (hb : s ≤ 1/3) :
    0 < (198/25)*bandPrimitive s - bandNumerator s := by
  apply interval_of_halfline (P := fun x => 0 < (198/25)*bandPrimitive x - bandNumerator x) ha hb
  · norm_num [bandPrimitive, bandNumerator, bandProfile]
  · intro t ht
    dsimp [bandNumerator, bandPrimitive, bandProfile]
    field_simp
    ring_nf
    positivity

private theorem recover_product_bound {c s : ℝ} (ha : 1/8 ≤ s) (hb : s ≤ 1/3)
    (h : 0 < c*bandPrimitive s - s*bandNumerator s) : s*rowBound s < c := by
  rw [← band_identity ha hb] at h
  by_contra! hn
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hn) (band_positive ha hb).le]

private theorem recover_bound {c s : ℝ} (ha : 1/8 ≤ s) (hb : s ≤ 1/3)
    (h : 0 < c*bandPrimitive s - bandNumerator s) : rowBound s < c := by
  rw [← band_identity ha hb] at h
  by_contra! hn
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hn) (band_positive ha hb).le]

theorem rowBound_first {s : ℝ} (ha : 1/8 ≤ s) (hb : s ≤ 11/80) :
    s * rowBound s < 6/5 :=
  recover_product_bound ha (by linarith) (band_first ha hb)

theorem rowBound_second {s : ℝ} (ha : 11/80 ≤ s) (hb : s ≤ 5/32) :
    s * rowBound s < 127/100 :=
  recover_product_bound (by linarith) (by linarith) (band_second ha hb)

theorem rowBound_third {s : ℝ} (ha : 5/32 ≤ s) (hb : s ≤ 7/40) :
    rowBound s < 8 :=
  recover_bound (by linarith) (by linarith) (band_third ha hb)

theorem rowBound_fourth {s : ℝ} (ha : 7/40 ≤ s) :
    rowBound s < 198/25 := by
  by_cases h : s ≤ 1/3
  · exact recover_bound (by linarith) h (band_fourth ha h)
  · have hl : ¬s < -(1:ℝ)/3 := by linarith
    simp only [rowBound, outerProfile, outerPrimitive, ite_eq_right hl, ite_eq_right h]
    linarith

private theorem weightedRowBound_mul {s : ℝ} (hs : 0 < s) :
    weightedRowBound s * s = 1 + outerWeight s * (s * rowBound s - 1) := by
  unfold weightedRowBound
  field_simp
  ring

private theorem weightedRowBound_first {s : ℝ}
    (hzs : interfaceLevel ≤ s) (hsb : s < 11/80) :
    weightedRowBound s ≤ interfaceInv := by
  have hzlo := interfaceLevel_bounds.1
  have hz : 0 < interfaceLevel := by linarith
  have hs : 0 < s := hz.trans_le hzs
  have hu := interfaceInv_bounds.1
  have hid : interfaceInv * interfaceLevel = 1 := by
    unfold interfaceLevel
    field_simp [ne_of_gt (by linarith : 0 < interfaceInv)]
  have hw : outerWeight s = interfaceWeight s := ite_eq_left hsb
  have hw0 : 0 ≤ outerWeight s := hw ▸ interfaceWeight_nonneg hzs
  have hwlin := interfaceWeight_le_linear hzs
  rw [← hw] at hwlin
  have hwz := (le_div_iff₀ (show 0 < 13 * interfaceLevel ^ 3 by positivity)).mp hwlin
  have hd := rowBound_first (by linarith : 1/8 ≤ s) hsb.le
  have hmul := weightedRowBound_mul hs
  have hr : weightedRowBound s*s ≤ 1 + outerWeight s/5 := by
    nlinarith only [hmul, mul_nonneg hw0 (sub_nonneg.mpr hd.le)]
  have hzsq : 1/5 ≤ 13*interfaceLevel^2 := by
    nlinarith [sq_nonneg (interfaceLevel-1/8)]
  have hweight : outerWeight s * interfaceLevel / 5 ≤ s - interfaceLevel := by
    nlinarith only [hwz, mul_nonneg (mul_nonneg hw0 hz.le) (sub_nonneg.mpr hzsq)]
  by_contra! hn
  have h1 := mul_nonneg (sub_nonneg.mpr hr) hz.le
  have h2 := mul_pos (sub_pos.mpr hn) (mul_pos hs hz)
  nlinarith only [h1, h2, hweight, congrArg (fun q : ℝ => q*s) hid]

private theorem weightedRowBound_second {s : ℝ} (ha : 11/80 ≤ s) (hb : s ≤ 5/32) :
    weightedRowBound s ≤ 198/25 := by
  have hs : 0 < s := by linarith
  have hw : outerWeight s = tableWeight s := ite_eq_right (not_lt.mpr ha)
  have hw0 := (tableWeight_bounds s).1
  have hwlin := tableWeight_slope_bound (by linarith : 1/8 ≤ s)
  have hd := rowBound_second ha hb
  have he := weightedRowBound_mul hs
  rw [hw] at he
  by_contra! hn
  nlinarith only [he, hwlin, ha, mul_pos (sub_pos.mpr hn) hs,
    mul_nonneg hw0 (sub_nonneg.mpr hd.le)]

private theorem weightedRowBound_le_of_bounds {s a b : ℝ}
    (hw : 0 ≤ outerWeight s) (hw' : outerWeight s ≤ 1)
    (ha : 1 / s ≤ a) (hb : rowBound s ≤ b) :
    weightedRowBound s ≤ (1 - outerWeight s)*a + outerWeight s*b := by
  unfold weightedRowBound
  rw [div_eq_mul_one_div (1 - outerWeight s) s]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw'))
    (mul_le_mul_of_nonneg_left hb hw)

/-- The complete scalar estimate on tie-ended rows, throughout the
part of the exterior field where a winner's level is at most one. -/
theorem weightedRowBound_le_interfaceInv {s : ℝ}
    (hzs : interfaceLevel ≤ s) (_hsone : s ≤ 1) :
    weightedRowBound s ≤ interfaceInv := by
  by_cases h : s < 11/80
  · exact weightedRowBound_first hzs h
  have ha := le_of_not_gt h
  have hu := interfaceInv_bounds.1
  by_cases hb : s ≤ 5/32
  · exact (weightedRowBound_second ha hb).trans hu.le
  have hs : 0 < s := by linarith
  have hwt : outerWeight s = tableWeight s := ite_eq_right h
  have hw : 0 ≤ outerWeight s ∧ outerWeight s ≤ 1 := hwt ▸ tableWeight_bounds s
  by_cases hd : s ≤ 7/40
  · have hi : 1 / s ≤ 32/5 := (div_le_iff₀ hs).mpr (by linarith)
    have hD := rowBound_third (by linarith : 5/32 ≤ s) hd
    have hcap := weightedRowBound_le_of_bounds hw.1 hw.2 hi hD.le
    have htab := tableWeight_middle_bound hd
    rw [← hwt] at htab
    linarith
  · have hi : 1 / s ≤ 198/25 := (div_le_iff₀ hs).mpr (by linarith)
    have hD := rowBound_fourth (by linarith : 7/40 ≤ s)
    have hcap := weightedRowBound_le_of_bounds hw.1 hw.2 hi hD.le
    linarith

private theorem outerProfile_eq_band {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    outerProfile x = bandProfile x := by
  simp only [outerProfile, ite_eq_right (show ¬x < -(1:ℝ)/3 by linarith), ite_eq_left hx']

private theorem outerProfile_eq_zero {x : ℝ} (hx : 1/3 < x) : outerProfile x = 0 := by
  simp only [outerProfile, ite_eq_right (show ¬x < -(1:ℝ)/3 by linarith), ite_eq_right hx.not_ge]

theorem outerProfile_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ outerProfile x := by
  by_cases hh : x ≤ 1/3
  · rw [outerProfile_eq_band hx hh]
    apply interval_of_halfline (P := fun t => 0 ≤ bandProfile t) hx hh
    · norm_num [bandProfile]
    · intro t ht
      dsimp [bandProfile]
      field_simp
      ring_nf
      positivity
  · rw [outerProfile_eq_zero (lt_of_not_ge hh)]

/-- The chord between 0 and s majorizes the quintic profile on the band.
The difference factors into a positive multiple of r(1-r²). -/
private theorem band_chord {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/3)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    bandProfile (r*s) ≤ (1-r)/4 + r*bandProfile s := by
  have hr2 : r^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1+r by linarith)]
  have hs2 : s^2 ≤ 1/9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 1/3+s by linarith)]
  have hk : 0 ≤ 189/32 - (729/64)*s^2*(1+r^2) := by
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hr2)]
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs 3) hr)
      (sub_nonneg.mpr hr2)) hk
  unfold bandProfile
  nlinarith only [hp]

theorem outerProfile_chord {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    outerProfile (r*s) ≤ (1-r)/4 + r*outerProfile s := by
  have hrsp := mul_nonneg hr hs
  by_cases h : s ≤ 1/3
  · have hrs : r*s ≤ 1/3 := (mul_le_of_le_one_left hs hr').trans h
    rw [outerProfile_eq_band hrsp hrs, outerProfile_eq_band hs h]
    exact band_chord hs h hr hr'
  · have hlarge : 1/3 < s := lt_of_not_ge h
    rw [outerProfile_eq_zero hlarge]
    by_cases hsmall : r*s ≤ 1/3
    · rw [outerProfile_eq_band hrsp hsmall]
      have hch := band_chord (s := 1/3) (r := 3*(r*s)) (by norm_num) le_rfl
        (by positivity) (by linarith)
      have he : 3*(r*s)*(1/3) = r*s := by ring
      rw [he, show bandProfile (1/3) = 0 by norm_num [bandProfile]] at hch
      nlinarith [mul_nonneg hr (sub_nonneg.mpr hlarge.le)]
    · rw [outerProfile_eq_zero (lt_of_not_ge hsmall)]
      linarith

/-- The symmetric product on a tie is bounded by its value at two
matching endpoints of the square. -/
theorem profile_pair_bound {s p q : ℝ} (hs : 0 < s)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s) :
    outerProfile p * outerProfile q + outerProfile (s-p) * outerProfile (s-q)
      ≤ 1/16 + outerProfile s ^ 2 := by
  let r := p/s
  let t := q/s
  have hr : 0 ≤ r := div_nonneg hp hs.le
  have ht : 0 ≤ t := div_nonneg hq hs.le
  have hr' : r ≤ 1 := (div_le_one hs).mpr hp'
  have ht' : t ≤ 1 := (div_le_one hs).mpr hq'
  have hrs : r*s = p := div_mul_cancel₀ _ hs.ne'
  have hts : t*s = q := div_mul_cancel₀ _ hs.ne'
  have hR : (1-r)*s = s-p := by nlinarith only [hrs]
  have hT : (1-t)*s = s-q := by nlinarith only [hts]
  have hpc := outerProfile_chord hs.le hr hr'
  have hqc := outerProfile_chord hs.le ht ht'
  have hPc := outerProfile_chord hs.le (sub_nonneg.mpr hr') (show 1-r ≤ 1 by linarith)
  have hQc := outerProfile_chord hs.le (sub_nonneg.mpr ht') (show 1-t ≤ 1 by linarith)
  rw [hrs] at hpc
  rw [hts] at hqc
  rw [hR] at hPc
  rw [hT] at hQc
  have hlow := mul_le_mul hpc hqc (outerProfile_nonneg hq) ((outerProfile_nonneg hp).trans hpc)
  have hupp := mul_le_mul hPc hQc (outerProfile_nonneg (sub_nonneg.mpr hq'))
    ((outerProfile_nonneg (sub_nonneg.mpr hp')).trans hPc)
  have hcross := add_nonneg (mul_nonneg hr (sub_nonneg.mpr ht')) (mul_nonneg ht (sub_nonneg.mpr hr'))
  nlinarith only [hlow, hupp, mul_nonneg hcross (sq_nonneg (1/4 - outerProfile s))]

def outerKappa (x : ℝ) : ℝ :=
  if |x| ≤ 1/3 then -(9/64)*(1-(3*x)^2)*(9-5*(3*x)^2) else 0

theorem outerKappa_floor (x : ℝ) : -(81/64) ≤ outerKappa x := by
  unfold outerKappa
  split_ifs with h
  · obtain ⟨hl, hu⟩ := abs_le.mp h
    have hsq : (3*x)^2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ x+1/3 by linarith)]
    have h' := mul_nonneg (sq_nonneg (3*x)) (show 0 ≤ 14 - 5*(3*x)^2 by linarith)
    nlinarith only [h']
  · norm_num

def stripTie (s p q : ℝ) : ℝ :=
  1/2 + (2-s)*outerKappa (p-q) - ((2-s)/outerPrimitive s) *
    (outerProfile p*outerProfile q + outerProfile (s-p)*outerProfile (s-q))

def blendedTie (s p q : ℝ) : ℝ :=
  (1-outerWeight s)*(1-1/s) + outerWeight s * stripTie s p q

private theorem outerPrimitive_pos {s : ℝ} (ha : 1/8 ≤ s) : 0 < outerPrimitive s := by
  have h : ¬s < -(1:ℝ)/3 := by linarith
  by_cases hh : s ≤ 1/3
  · simp only [outerPrimitive, ite_eq_right h, ite_eq_left hh]
    exact band_positive ha hh
  · simp only [outerPrimitive, ite_eq_right h, ite_eq_right hh]
    norm_num

theorem stripTie_lower {s p q : ℝ} (ha : 1/8 ≤ s) (hb : s ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s) :
    1 - rowBound s ≤ stripTie s p q := by
  have hI := outerPrimitive_pos ha
  have h2 : 0 ≤ 2-s := by linarith
  have hK := mul_le_mul_of_nonneg_left (outerKappa_floor (p-q)) h2
  have hP := mul_le_mul_of_nonneg_left
    (profile_pair_bound (by linarith : 0<s) hp hp' hq hq') (div_nonneg h2 hI.le)
  unfold stripTie rowBound
  rw [div_eq_mul_inv] at hP
  simp only [div_eq_mul_inv] at hK ⊢
  nlinarith only [hK, hP]

theorem tie_ended_component_floor {s p q l component : ℝ}
    (hz : interfaceLevel ≤ s) (hb : s ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s)
    (hl : 0 ≤ l) (hrow : 3*l/2 - 1 + blendedTie s p q ≤ component) :
    -interfaceInv ≤ component := by
  have ha : 1/8 ≤ s := (interfaceLevel_bounds.1.le).trans hz
  have h := stripTie_lower ha hb hp hp' hq hq'
  have hw : 0 ≤ outerWeight s := by
    unfold outerWeight
    split_ifs
    · exact interfaceWeight_nonneg hz
    · exact (tableWeight_bounds s).1
  have hmul := mul_le_mul_of_nonneg_left h hw
  have hbound := weightedRowBound_le_interfaceInv hz hb
  unfold blendedTie at hrow
  unfold weightedRowBound at hbound
  simp only [div_eq_mul_inv] at hbound hrow
  nlinarith only [hmul, hrow, hbound, hl]

open MeasureTheory in
/-- Integrating the row deficit carries the upper derivative bound back
from the endpoint to any point on the row. -/
theorem row_from_endpoint {F : ℝ → ℝ} {l endpoint : ℝ}
    (hle : l ≤ endpoint) (hF : AbsolutelyContinuousOnInterval F l endpoint)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Icc l endpoint), deriv F t ≤ 3/2) :
    F endpoint - 3*(endpoint-l)/2 ≤ F l := by
  have h := intervalIntegral.integral_mono_ae_restrict hle hF.intervalIntegrable_deriv
    (g := fun _ : ℝ => (3/2 : ℝ)) intervalIntegrable_const hderiv
  rw [hF.integral_deriv_eq_sub, intervalIntegral.integral_const] at h
  simpa [smul_eq_mul] using (show F endpoint - 3*(endpoint-l)/2 ≤ F l by
    simp only [smul_eq_mul] at h
    linarith)

open MeasureTheory in
theorem face_row_floor {F : ℝ → ℝ} {h l endpoint : ℝ}
    (hl : 0 ≤ l) (hle : l ≤ endpoint)
    (hF : AbsolutelyContinuousOnInterval F l endpoint)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Icc l endpoint), deriv F t ≤ 3/2)
    (hface : endpoint = h+1/3) (hvalue : F endpoint = 3*h/2) :
    -interfaceInv ≤ F l := by
  have hb := row_from_endpoint hle hF hderiv
  linarith [interfaceInv_bounds.1]

open MeasureTheory in
theorem tie_row_floor {F : ℝ → ℝ} {s p q l endpoint other : ℝ}
    (hz : interfaceLevel ≤ s) (hb : s ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s)
    (hl : 0 ≤ l) (hle : l ≤ endpoint)
    (hF : AbsolutelyContinuousOnInterval F l endpoint)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Icc l endpoint), deriv F t ≤ 3/2)
    (hother : other ≤ 3*(s-endpoint)/2)
    (htie : F endpoint + other = 3*s/2 - 1 + blendedTie s p q) :
    -interfaceInv ≤ F l := by
  apply tie_ended_component_floor hz hb hp hp' hq hq' hl
  linarith [row_from_endpoint hle hF hderiv]

/-- Face-ended rows, tie-ended rows, and the two regions above level one
share a single component floor. The inputs are the four geometric row
estimates from Sections 5 and 7. -/
theorem outer_component_floor {s component : ℝ}
    (h : (-1/2 ≤ component) ∨
      (interfaceLevel ≤ s ∧ s ≤ 1 ∧ -weightedRowBound s ≤ component) ∨
      (-2955/704 ≤ component) ∨ (-123/64 ≤ component)) :
    -interfaceInv ≤ component := by
  have hu := interfaceInv_bounds.1
  rcases h with h | ⟨hz, hs, h⟩ | h | h
  · linarith
  · linarith [weightedRowBound_le_interfaceInv hz hs]
  · linarith
  · linarith

end

end

end ShiftedAuction
