module

public import ShiftedAuction.CornerIntegration
public import ShiftedAuction.Threshold
import Mathlib.Tactic

/-! # Boundary values of the clipped corner field

The field uses the central branch at either switching curve. On the outer
level these curves meet at the midpoint, which has zero line measure.
-/

namespace ShiftedAuction.Boundary

@[expose] public section
noncomputable section

open MeasureTheory Set

/-- The winning report determines the branch through its first coordinate.
These two strict tests agree with the tie convention of `cornerField`. -/
theorem cornerField_branches {e z Z s : ℝ} (ht : 0 < max e z)
    (htZ : max e z < Z) (hZ : Z ≤ 1/3) (hts : max e z ≤ s) (hsZ : s ≤ Z)
    (x : ℝ) :
    cornerField Z e s x z =
      if s - switchX (max e z) Z s < x then (side Z s, 0)
      else if x < switchX (max e z) Z s then (0, side Z s)
      else (center s (max e z), center s (max e z)) := by
  let t := max e z
  have hg := slopeGap_pos ht htZ hZ
  change 0 < slopeGap t Z at hg
  have hslope := streamSlope_sub ht.ne' (ht.trans htZ).ne' s
  have hf : 2 * slopeGap t Z * switchX t Z s = s * streamSlope t s - 1 := by
    unfold switchX
    field_simp [show slopeGap t Z ≠ 0 from hg.ne']
  have hL : centralStream t s x - lowerStream Z s x =
      slopeGap t Z * (x-switchX t Z s) := by
    change streamSlope t s - streamSlope Z s = slopeGap t Z at hslope
    unfold centralStream lowerStream
    nlinarith [congrArg (fun v : ℝ => x*v) hslope]
  have hU : upperStream Z s x - centralStream t s x =
      slopeGap t Z * (s-switchX t Z s-x) := by
    unfold centralStream upperStream
    nlinarith [congrArg (fun v : ℝ => (s-x)*v) hslope]
  have hl : centralStream t s x < lowerStream Z s x ↔ x < switchX t Z s := by
    rw [← sub_neg, hL]
    simp [mul_neg_iff, hg, not_lt.mpr hg.le]
  have hu : upperStream Z s x < centralStream t s x ↔ s-switchX t Z s < x := by
    rw [← sub_neg, hU]
    simp [mul_neg_iff, hg, not_lt.mpr hg.le]
  unfold cornerField
  dsimp only
  change (if upperStream Z s x < centralStream t s x then _ else
    if centralStream t s x < lowerStream Z s x then _ else _) = _
  by_cases h : upperStream Z s x < centralStream t s x
  · rw [if_pos h, if_pos (hu.mp h)]
  rw [if_neg h, if_neg (fun hh => h (hu.mpr hh))]
  by_cases h' : centralStream t s x < lowerStream Z s x
  · rw [if_pos h', if_pos (hl.mp h')]
  · rw [if_neg h', if_neg (fun hh => h' (hl.mpr hh))]

theorem switchX_inner {t Z : ℝ} (ht : t ≠ 0) : switchX t Z t = 0 := by
  simp [switchX, streamSlope, one_div, ht]

theorem switchX_outer {t Z : ℝ} (ht : 0 < t) (htZ : t < Z) (hZ : Z ≤ 1/3) :
    switchX t Z Z = Z/2 := by
  have hg := slopeGap_pos ht htZ hZ
  have hz := (ht.trans htZ).ne'
  have hs := streamSlope_sub ht.ne' hz Z
  have h : Z * streamSlope Z Z = 1 := by simp [streamSlope, one_div, hz]
  unfold switchX
  apply (div_eq_iff (by positivity : 2 * slopeGap t Z ≠ 0)).2
  nlinarith [congrArg (fun v : ℝ => Z*v) hs]

/-- The central branch covers the entire inner level. -/
theorem cornerField_inner {e z Z : ℝ} (ht : 0 < max e z) (htZ : max e z < Z)
    (hZ : Z ≤ 1/3) {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ max e z) :
    cornerField Z e (max e z) x z =
      (center (max e z) (max e z), center (max e z) (max e z)) := by
  rw [cornerField_branches ht htZ hZ le_rfl htZ.le, switchX_inner ht.ne']
  simp [not_lt.mpr hx, not_lt.mpr hxt]

/-- Both endpoint fluxes use this scalar function of the level. -/
def levelTrace (s : ℝ) : ℝ := 3*s/2 - 1/s

theorem cornerField_inner_sum {e z Z : ℝ} (ht : 0 < max e z) (htZ : max e z < Z)
    (hZ : Z ≤ 1/3) {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ max e z) :
    (cornerField Z e (max e z) x z).1 + (cornerField Z e (max e z) x z).2 =
      levelTrace (max e z) := by
  rw [cornerField_inner ht htZ hZ hx hxt]
  dsimp [center, levelTrace]
  field_simp [ht.ne']
  <;> ring

/-- On the outer level, both side branches have the radial flux. The value
chosen at the single point where both switches meet may be different. -/
theorem cornerField_outer_sum {e z Z : ℝ} (ht : 0 < max e z) (htZ : max e z < Z)
    (hZ : Z ≤ 1/3) {x : ℝ} (hx : x ≠ Z/2) :
    (cornerField Z e Z x z).1 + (cornerField Z e Z x z).2 = levelTrace Z := by
  rw [cornerField_branches ht htZ hZ htZ.le le_rfl, switchX_outer ht htZ hZ]
  have h : Z-Z/2 = Z/2 := by ring
  rw [h]
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h, not_lt.mpr h.le, side, levelTrace]
    <;> ring
  · simp [h, side, levelTrace]
    <;> ring

theorem cornerField_outer_sum_ae {e z Z : ℝ} (ht : 0 < max e z)
    (htZ : max e z < Z) (hZ : Z ≤ 1/3) :
    ∀ᵐ x : ℝ ∂volume,
      (cornerField Z e Z x z).1 + (cornerField Z e Z x z).2 = levelTrace Z := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (Z/2)] with x hx
  exact cornerField_outer_sum ht htZ hZ hx

/-- At the reserve the two inner components have the no-sale value. -/
theorem cornerField_reserve {c z Z x : ℝ} (hz : z ≤ reserve c)
    (heZ : reserve c < Z) (hZ : Z ≤ 1/3) (hx : 0 ≤ x) (hxe : x ≤ reserve c) :
    cornerField Z (reserve c) (reserve c) x z = (-c,-c) := by
  have hm : max (reserve c) z = reserve c := max_eq_left hz
  have h := cornerField_inner (e := reserve c) (z := z) (Z := Z)
    (by simpa only [hm] using reserve_pos c) (by simpa only [hm] using heZ) hZ hx
    (by simpa only [hm] using hxe)
  rw [hm] at h
  rw [h]
  have hcenter : center (reserve c) (reserve c) = -c := by
    simpa only [center, centralEntry, neg_div] using centralEntry_at_reserve c
  rw [hcenter]

/-- The lower bound for each actual component holds on all branches,
including switching ties. -/
theorem cornerField_floor {c s z : ℝ} (hc : criticalShift ≤ c)
    (hts : max (reserve c) z ≤ s) (x : ℝ) :
    -c ≤ (cornerField interfaceLevel (reserve c) s x z).1 ∧
      -c ≤ (cornerField interfaceLevel (reserve c) s x z).2 := by
  have hp : 0 ≤ c := by linarith [interfaceInv_bounds.1, interfaceInv_lt_criticalShift]
  have hk : -c ≤ center s (max (reserve c) z) := by
    simpa only [centralEntry, center, neg_div] using centralEntry_floor (le_max_left (reserve c) z) hts
  have hw : -c ≤ side interfaceLevel s := by
    simpa [side, sideEntry, interfaceLevel, one_div] using
      sideEntry_floor hc ((le_max_left (reserve c) z).trans hts)
  unfold cornerField
  dsimp only
  split
  · exact ⟨hw, neg_nonpos.mpr hp⟩
  split
  · exact ⟨neg_nonpos.mpr hp, hw⟩
  · exact ⟨hk,hk⟩

end
end
end ShiftedAuction.Boundary
