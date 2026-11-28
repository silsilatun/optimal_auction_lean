module

public import ShiftedAuction.LowDensity

/-! # Tie inequalities on the low levels

The formulas in the derivative table express the slack M₁ as the
weighted sum of two member slacks minus the correction for the derivative
of the weight. This file evaluates those expressions on their exact domains.
-/

namespace ShiftedAuction

@[expose] public section
noncomputable section

def radialSlack (s p q : ℝ) : ℝ := p*(1/s^2 - 3/2) + 3*q/2

def pureStripSlack (s p q : ℝ) : ℝ :=
  let e := p-q
  1/2 - 3*e/2 - bandProfile e + (1-p)*bandSlopeMagnitude e
    + (bandProfile (s-q) + bandSlopeMagnitude (s-q))*bandTail s (s-p)
    - (bandProfile q + bandSlopeMagnitude q)*bandTail s p
    + (2-s)*bandProfile (s-q)/bandPrimitive s *
      (bandProfile (s-p) - bandProfile s*bandPrimitive (s-p)/bandPrimitive s)
    + (2-s)*bandProfile s*bandProfile q*bandPrimitive p / bandPrimitive s^2

def tieCorrection (s p q : ℝ) : ℝ :=
  (s-p)/(2*s) - bandProfile (p-q) +
    bandProfile (s-q)*bandTail s (s-p) - bandProfile q*bandTail s p

def mixingSlack (s p q w dw : ℝ) : ℝ :=
  (1-w)*radialSlack s p q + w*pureStripSlack s p q -
    dw*(2-s)*tieCorrection s p q

/-- Homogeneous coordinates for the level and the two positions on the tie.
Endpoints of all three intervals are included. -/
theorem from_box {lo hi s p q : ℝ} {J : ℝ → ℝ → ℝ → Prop}
    (hspan : lo < hi) (hs : 0 < s) (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hp : 0 ≤ p) (hp' : p ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s)
    (h : ∀ a b r u t v : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ r → 0 ≤ u → 0 ≤ t → 0 ≤ v →
      0 < a+b → 0 < r+u → 0 < t+v →
      let z := (lo*a+hi*b)/(a+b)
      J z (r/(r+u)*z) (t/(t+v)*z)) : J s p q := by
  have hh := h (hi-s) (s-lo) p (s-p) q (s-q) (by linarith) (by linarith) hp
    (by linarith) hq (by linarith) (by linarith) (by linarith) (by linarith)
  dsimp only at hh
  have he : (lo*(hi-s)+hi*(s-lo))/(hi-s+(s-lo)) = s := by
    apply (div_eq_iff (by linarith)).mpr
    ring
  rw [he] at hh
  simpa only [add_sub_cancel, div_mul_cancel₀ _ hs.ne'] using hh

def pureNum (s p q : ℝ) : ℝ :=
  let i := bandPrimitive s
  let e := p-q
  (1/2 - 3*e/2 - bandProfile e + (1-p)*bandSlopeMagnitude e)*i^2
    + (bandProfile (s-q) + bandSlopeMagnitude (s-q))*(i-bandPrimitive (s-p))*i
    - (bandProfile q + bandSlopeMagnitude q)*(i-bandPrimitive p)*i
    + (2-s)*bandProfile (s-q)*(bandProfile (s-p)*i-bandProfile s*bandPrimitive (s-p))
    + (2-s)*bandProfile s*bandProfile q*bandPrimitive p

def radialNum (s p q : ℝ) : ℝ := p*(1-3*s^2/2) + 3*q*s^2/2

def correctionNum (s p q : ℝ) : ℝ :=
  let i := bandPrimitive s
  (s-p)*i/2 - s*bandProfile (p-q)*i +
    s*bandProfile (s-q)*(i-bandPrimitive (s-p)) - s*bandProfile q*(i-bandPrimitive p)

theorem pureNum_eq {s p q : ℝ} (hi : bandPrimitive s ≠ 0) :
    pureStripSlack s p q * bandPrimitive s^2 = pureNum s p q := by
  dsimp [pureStripSlack, pureNum, bandTail]
  field_simp [hi]

theorem radialNum_eq {s p q : ℝ} (hs : s ≠ 0) :
    radialSlack s p q * s^2 = radialNum s p q := by
  unfold radialSlack radialNum
  field_simp [hs]

theorem correctionNum_eq {s p q : ℝ} (hs : s ≠ 0) (hi : bandPrimitive s ≠ 0) :
    tieCorrection s p q * (s*bandPrimitive s) = correctionNum s p q := by
  dsimp [tieCorrection, bandTail, correctionNum]
  field_simp [hi, hs]


end

end

end ShiftedAuction
