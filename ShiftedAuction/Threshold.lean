module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! # The reserve and the sufficient shift

The corner of the allocation region uses the positive solution of
`3 e² + 4 c e = 2`. The number `criticalShift` makes the side-branch
floor bind. All bounds below are real inequalities with rational endpoints.
-/

namespace ShiftedAuction

@[expose] public section
noncomputable section

/-- The reserve in excess of the common valuation shift. -/
def reserve (c : ℝ) : ℝ := (Real.sqrt (4 * c ^ 2 + 6) - 2 * c) / 3

theorem reserve_pos (c : ℝ) : 0 < reserve c := by
  have h := Real.sq_sqrt (show 0 ≤ 4 * c ^ 2 + 6 by positivity)
  have h' := Real.sqrt_nonneg (4 * c ^ 2 + 6)
  unfold reserve
  by_contra! hn
  have hle : Real.sqrt (4 * c ^ 2 + 6) ≤ 2 * c := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 2 * c + Real.sqrt (4 * c ^ 2 + 6) by linarith)]

theorem reserve_quadratic (c : ℝ) :
    3 * reserve c ^ 2 + 4 * c * reserve c = 2 := by
  unfold reserve
  nlinarith [Real.sq_sqrt (show 0 ≤ 4 * c ^ 2 + 6 by positivity)]

/-- Increasing the valuation shift decreases the positive reserve. -/
theorem reserve_antitone : Antitone reserve := by
  intro a b hab
  by_contra! h
  have ha := reserve_pos a
  have hb := reserve_pos b
  have haeq := reserve_quadratic a
  have hbeq := reserve_quadratic b
  have hk : 0 < 3 * reserve b + 3 * reserve a + 4 * a := by
    have hk' : 0 < reserve a * (3 * reserve a + 4 * a) := by nlinarith
    have hfac : 0 < 3 * reserve a + 4 * a := (mul_pos_iff_of_pos_left ha).mp hk'
    linarith
  nlinarith [mul_pos (sub_pos.mpr h) hk,
    mul_nonneg (sub_nonneg.mpr hab) hb.le]

theorem reserve_at_five_fourths : reserve (5/4) = 1/3 := by
  have h := reserve_quadratic (5/4)
  have hp := reserve_pos (5/4)
  have hfactor : (reserve (5/4) - 1/3) * (3 * reserve (5/4) + 6) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfactor with h₁ | h₂ <;> linarith

theorem reserve_le_third {c : ℝ} (hc : 5/4 ≤ c) : reserve c ≤ 1/3 :=
  (reserve_antitone hc).trans_eq reserve_at_five_fourths

/-- Reciprocal of the level at which the two vector fields meet. -/
def interfaceInv : ℝ := Real.sqrt ((80/11 : ℝ) ^ 2 + 26 * Real.log (800/543))

def interfaceLevel : ℝ := 1 / interfaceInv

def cornerTarget : ℝ := interfaceInv + 3 / (2 * interfaceInv)

/-- The value of the reserve where the side-branch floor binds. -/
def criticalReserve : ℝ :=
  1 / (cornerTarget + Real.sqrt (cornerTarget ^ 2 - 9/2))

def criticalShift : ℝ := cornerTarget - 3 * criticalReserve

/-- The logarithm estimate uses its odd power series at 257/1343.
Three terms are enough for the strict rational upper bound. -/
theorem interface_log_bounds :
    2 * (257/1343 : ℝ) < Real.log (800/543) ∧ Real.log (800/543) < 97/250 := by
  have hlow := Real.lt_log_one_add_of_pos (show 0 < (257/543 : ℝ) by norm_num)
  norm_num at hlow
  have ht := Real.sum_range_sub_log_div_le
    (show |(257/1343 : ℝ)| < 1 by norm_num) 3
  have hu := (abs_le.mp ht).2
  norm_num [Finset.sum_range_succ] at hu
  constructor <;> linarith

theorem interfaceInv_bounds :
    (198/25 : ℝ) < interfaceInv ∧ interfaceInv < 7937/1000 := by
  obtain ⟨hl, hu⟩ := interface_log_bounds
  have harg : 0 ≤ (80/11 : ℝ) ^ 2 + 26 * Real.log (800/543) := by linarith
  have hs : interfaceInv ^ 2 = (80/11 : ℝ) ^ 2 + 26 * Real.log (800/543) :=
    Real.sq_sqrt harg
  have hp : 0 ≤ interfaceInv := Real.sqrt_nonneg _
  constructor
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 198/25 + interfaceInv by linarith)]
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ interfaceInv + 7937/1000 by linarith)]

theorem interfaceLevel_bounds :
    (1/8 : ℝ) < interfaceLevel ∧ interfaceLevel < 11/80 := by
  obtain ⟨hl, hu⟩ := interfaceInv_bounds
  have h : 0 < interfaceInv := by linarith
  unfold interfaceLevel
  constructor
  · apply (lt_div_iff₀ h).mpr
    linarith
  · apply (div_lt_iff₀ h).mpr
    linarith

/-- The interpolation weight above the reserve corner, with upper endpoint `11/80`. -/
def interfaceWeight (s : ℝ) : ℝ :=
  1 - Real.exp ((1 / s ^ 2 - interfaceInv ^ 2) / 26)

theorem interfaceWeight_at_interface : interfaceWeight interfaceLevel = 0 := by
  have h : 1 / interfaceLevel ^ 2 = interfaceInv ^ 2 := by
    simp [interfaceLevel, one_div, inv_pow]
  simp [interfaceWeight, h]

theorem interfaceWeight_at_upper : interfaceWeight (11/80) = 257/800 := by
  obtain ⟨hl, _⟩ := interface_log_bounds
  have harg : 0 ≤ (80/11 : ℝ) ^ 2 + 26 * Real.log (800/543) := by linarith
  have hs : interfaceInv ^ 2 = (80/11 : ℝ) ^ 2 + 26 * Real.log (800/543) :=
    Real.sq_sqrt harg
  have h : ((1 / (11/80 : ℝ) ^ 2 - interfaceInv ^ 2) / 26) =
      -Real.log (800/543) := by rw [hs]; ring
  rw [interfaceWeight, h, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 800/543)]
  norm_num

theorem hasDerivAt_interfaceWeight {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt interfaceWeight ((1 - interfaceWeight s) / (13 * s ^ 3)) s := by
  have hsq := (hasDerivAt_id s).pow 2
  have hinv := hsq.inv (show (id s) ^ 2 ≠ 0 by simpa using pow_ne_zero 2 hs)
  have hsub := hinv.sub_const (interfaceInv ^ 2)
  have hexp := (hsub.div_const 26).exp
  convert hexp.const_sub 1 using 1
  · funext x
    simp [interfaceWeight, one_div]
  · simp [interfaceWeight, one_div]
    field_simp [hs]
    ring

theorem interfaceWeight_nonneg {s : ℝ} (hs : interfaceLevel ≤ s) :
    0 ≤ interfaceWeight s := by
  have hz : 0 < interfaceLevel := by linarith [interfaceLevel_bounds.1]
  have hle := one_div_le_one_div_of_le (sq_pos_of_pos hz)
    (show interfaceLevel ^ 2 ≤ s ^ 2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s + interfaceLevel by linarith)])
  have hi : 1 / interfaceLevel ^ 2 = interfaceInv ^ 2 := by
    simp [interfaceLevel, one_div, inv_pow]
  rw [hi] at hle
  unfold interfaceWeight
  exact sub_nonneg.mpr ((Real.exp_le_one_iff).mpr (by linarith))

/-- Linear control of the weight on the first interpolation interval. -/
theorem interfaceWeight_le_linear {s : ℝ} (hs : interfaceLevel ≤ s) :
    interfaceWeight s ≤ (s - interfaceLevel) / (13 * interfaceLevel ^ 3) := by
  have hz : 0 < interfaceLevel := by linarith [interfaceLevel_bounds.1]
  have hsp : 0 < s := hz.trans_le hs
  have hi : 1 / interfaceLevel ^ 2 = interfaceInv ^ 2 := by
    simp [interfaceLevel, one_div, inv_pow]
  have ht := Real.add_one_le_exp ((1 / s ^ 2 - interfaceInv ^ 2) / 26)
  calc
    interfaceWeight s ≤ (1 / interfaceLevel ^ 2 - 1 / s ^ 2) / 26 := by
      unfold interfaceWeight
      rw [hi]
      linarith
    _ ≤ (s - interfaceLevel) / (13 * interfaceLevel ^ 3) := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg (s - interfaceLevel))
        (show 0 ≤ 2*s + interfaceLevel by linarith)]

private theorem cornerTarget_bounds :
    (8 : ℝ) < cornerTarget ∧ cornerTarget < 813/100 := by
  obtain ⟨hl, hu⟩ := interfaceInv_bounds
  have hp : 0 < 2 * interfaceInv := by linarith
  have hlo : (18/100 : ℝ) < 3 / (2 * interfaceInv) := (lt_div_iff₀ hp).mpr (by linarith)
  have hhi : (3 : ℝ) / (2 * interfaceInv) < 19/100 := (div_lt_iff₀ hp).mpr (by linarith)
  unfold cornerTarget
  constructor <;> linarith

private theorem sqrt_corner_sq :
    Real.sqrt (cornerTarget ^ 2 - 9/2) ^ 2 = cornerTarget ^ 2 - 9/2 := by
  apply Real.sq_sqrt
  have hl := cornerTarget_bounds.1
  nlinarith [mul_self_nonneg (cornerTarget - 8)]

private theorem criticalReserve_bounds :
    (1/16 : ℝ) < criticalReserve ∧ criticalReserve < 1/8 := by
  obtain ⟨hl, hu⟩ := cornerTarget_bounds
  have hroot := Real.sqrt_nonneg (cornerTarget ^ 2 - 9/2)
  have hden : 0 < cornerTarget + Real.sqrt (cornerTarget ^ 2 - 9/2) := by linarith
  have htop : Real.sqrt (cornerTarget ^ 2 - 9/2) < 787/100 := by
    by_contra! hn
    nlinarith [sqrt_corner_sq,
      mul_nonneg (sub_nonneg.mpr hu.le) (show 0 ≤ 813/100 + cornerTarget by linarith),
      mul_nonneg (sub_nonneg.mpr hn)
        (show 0 ≤ Real.sqrt (cornerTarget ^ 2 - 9/2) + 787/100 by linarith)]
  unfold criticalReserve
  constructor
  · apply (lt_div_iff₀ hden).mpr
    linarith
  · apply (div_lt_iff₀ hden).mpr
    linarith

private theorem criticalReserve_quadratic :
    9 * criticalReserve ^ 2 - 4 * cornerTarget * criticalReserve + 2 = 0 := by
  have hh := cornerTarget_bounds.1
  have hr := Real.sqrt_nonneg (cornerTarget ^ 2 - 9/2)
  have hd : cornerTarget + Real.sqrt (cornerTarget ^ 2 - 9/2) ≠ 0 := by linarith
  have hs := sqrt_corner_sq
  unfold criticalReserve
  generalize Real.sqrt (cornerTarget ^ 2 - 9/2) = r at hd hs ⊢
  field_simp [hd]
  nlinarith only [hs]

theorem reserve_criticalShift : reserve criticalShift = criticalReserve := by
  have hq := reserve_quadratic criticalShift
  have he := criticalReserve_quadratic
  have hp := reserve_pos criticalShift
  have hr := criticalReserve_bounds
  have hh := cornerTarget_bounds.1
  have hc : 0 < criticalShift := by unfold criticalShift; linarith [hr.2]
  have hstar : 3 * criticalReserve ^ 2 + 4 * criticalShift * criticalReserve = 2 := by
    unfold criticalShift
    nlinarith
  have hk : 0 < 3 * (reserve criticalShift + criticalReserve) + 4 * criticalShift := by
    linarith [hr.1]
  have hz : (reserve criticalShift - criticalReserve) *
      (3 * (reserve criticalShift + criticalReserve) + 4 * criticalShift) = 0 := by
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt hk))

/-- At the binding floor the reserve lies strictly inside half the interface level. -/
theorem criticalReserve_lt_half_interface : criticalReserve < interfaceLevel / 2 := by
  have hu := interfaceInv_bounds.1
  have hp : 0 < 2 * interfaceInv := by linarith
  let d : ℝ := 3 / (2 * interfaceInv)
  have hd : d * (2 * interfaceInv) = 3 := div_mul_cancel₀ _ hp.ne'
  have hdu : d < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hr := Real.sqrt_nonneg (cornerTarget ^ 2 - 9/2)
  have hh : cornerTarget = interfaceInv + d := rfl
  have hdiff : interfaceInv - d < Real.sqrt (cornerTarget ^ 2 - 9/2) := by
    by_contra! hn
    have h : Real.sqrt (cornerTarget ^ 2 - 9/2) ^ 2 = (interfaceInv + d)^2 - 9/2 :=
      sqrt_corner_sq.trans (by rw [hh])
    nlinarith [mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ interfaceInv - d + Real.sqrt (cornerTarget ^ 2 - 9/2) by linarith)]
  have hden : 2 * interfaceInv < cornerTarget + Real.sqrt (cornerTarget ^ 2 - 9/2) := by
    linarith
  have hinv := one_div_lt_one_div_of_lt hp hden
  calc
    criticalReserve < 1 / (2 * interfaceInv) := hinv
    _ = interfaceLevel / 2 := by
      unfold interfaceLevel
      rw [div_div, mul_comm interfaceInv]

/-- The bound from the exterior field, `-interfaceInv`, is above the global floor. -/
theorem interfaceInv_lt_criticalShift : interfaceInv < criticalShift := by
  have h := criticalReserve_lt_half_interface
  unfold interfaceLevel at h
  have he : 3 * criticalReserve < 3 / (2 * interfaceInv) := by
    calc
      3 * criticalReserve < 3 * (1 / interfaceInv / 2) := by linarith
      _ = 3 / (2 * interfaceInv) := by
        have hp : interfaceInv ≠ 0 := ne_of_gt (by linarith [interfaceInv_bounds.1])
        field_simp [hp]
  unfold criticalShift cornerTarget
  linarith

theorem criticalShift_lt_rational : criticalShift < (397/50 : ℝ) := by
  obtain ⟨hl, hu⟩ := interfaceInv_bounds
  have hden : 0 < 2 * interfaceInv := by linarith
  have hfrac : (3 : ℝ) / (2 * interfaceInv) < 19/100 := (div_lt_iff₀ hden).mpr (by linarith)
  have he := criticalReserve_bounds.1
  unfold criticalShift cornerTarget
  linarith

/-- Beyond the critical shift both one-dimensional side branches obey the floor. -/
theorem wing_of_criticalShift_le {c : ℝ} (hc : criticalShift ≤ c) :
    cornerTarget ≤ c + 3 * reserve c := by
  have hlow := cornerTarget_bounds.1
  have hhigh := cornerTarget_bounds.2
  have he := criticalReserve_bounds.2
  have hs : (7 : ℝ) < criticalShift := by unfold criticalShift; linarith
  have hbind : criticalShift + 3 * reserve criticalShift = cornerTarget := by
    rw [reserve_criticalShift, criticalShift]
    ring
  have hsq : (criticalShift + cornerTarget) ^ 2 = 4 * criticalShift ^ 2 + 6 := by
    unfold reserve at hbind
    have h := Real.sq_sqrt (show 0 ≤ 4 * criticalShift ^ 2 + 6 by positivity)
    have hsum : criticalShift + cornerTarget = Real.sqrt (4 * criticalShift ^ 2 + 6) := by
      linarith
    rw [hsum, h]
  have hd : 0 ≤ 3*c + 3*criticalShift - 2*cornerTarget := by linarith
  have hbound : (c + cornerTarget)^2 ≤ 4*c^2 + 6 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hd]
  have hroot := Real.sq_sqrt (show 0 ≤ 4*c^2 + 6 by positivity)
  have hrootpos := Real.sqrt_nonneg (4*c^2 + 6)
  have hle : c + cornerTarget ≤ Real.sqrt (4*c^2 + 6) := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn)
      (show 0 < c + cornerTarget + Real.sqrt (4*c^2 + 6) by linarith)]
  unfold reserve
  linarith

/-- The three possible vectors in the corner have entries `0`, `centralEntry`
and `sideEntry`. The following inequalities certify all their component floors. -/
def centralEntry (t s : ℝ) : ℝ := -1 / (2*t) + 3 * (s/2 - t/4)

def sideEntry (s : ℝ) : ℝ := -interfaceInv + 3 * (s - interfaceLevel/2)

theorem centralEntry_at_reserve (c : ℝ) :
    centralEntry (reserve c) (reserve c) = -c := by
  have hp := (reserve_pos c).ne'
  unfold centralEntry
  field_simp [hp]
  nlinarith [reserve_quadratic c]

theorem centralEntry_floor {c t s : ℝ} (het : reserve c ≤ t) (hts : t ≤ s) :
    -c ≤ centralEntry t s := by
  have hp := reserve_pos c
  have hinv := one_div_le_one_div_of_le (show 0 < 2 * reserve c by linarith)
    (show 2 * reserve c ≤ 2 * t by linarith)
  rw [← centralEntry_at_reserve c]
  unfold centralEntry
  simp only [neg_div]
  linarith

theorem sideEntry_floor {c s : ℝ} (hc : criticalShift ≤ c) (hes : reserve c ≤ s) :
    -c ≤ sideEntry s := by
  have hw := wing_of_criticalShift_le hc
  have hu := interfaceInv_bounds.1
  have hp : interfaceInv ≠ 0 := ne_of_gt (by linarith)
  have hi : (3:ℝ) / (2*interfaceInv) = 3 * (interfaceLevel/2) := by
    unfold interfaceLevel
    field_simp [hp]
  unfold cornerTarget at hw
  rw [hi] at hw
  unfold sideEntry
  linarith

end

end

end ShiftedAuction
