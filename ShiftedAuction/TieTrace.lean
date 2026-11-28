module

public import ShiftedAuction.MiddleStrip
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The sum of the two field components at a tie is a tangential derivative.
On a fixed winner level the mixing weight is constant, including at its knots. -/

namespace ShiftedAuction.OuterField

@[expose] public section
noncomputable section
open Set

def stripPositionDerivative (s p x : ℝ) :=
  outerProfile (p-x)+(1-s+p)*outerKappa (p-x) -
    (outerProfile (s-x)*outerProfile (s-p)+(1-s)*outerProfile x*outerProfile p)/outerPrimitive s

theorem hasDerivAt_strip_position {s : ℝ} (hs : 0 < s) (p x : ℝ) :
    HasDerivAt (fun t => strip s t x) (stripPositionDerivative s p x) p := by
  have hp := hasDerivAt_id p
  have hi := (primitive_pos hs).ne'
  have he := (hasDerivAt_outerProfile (p-x)).comp p (hp.sub_const x)
  have hI := (hasDerivAt_outerPrimitive (s-p)).comp p (hp.const_sub s)
  have hq := (hI.div_const (outerPrimitive s)).const_sub 1
  have hQ := ((hasDerivAt_outerPrimitive p).div_const (outerPrimitive s)).const_sub 1
  have h := (((hp.const_add (1-s)).mul he).sub (hq.const_mul (outerProfile (s-x)))).add
    (hQ.const_mul ((1-s)*outerProfile x))
  convert h using 1
  · rfl
  · simp [stripPositionDerivative]
    field_simp [hi]
    <;> ring

theorem weight_pure {s : ℝ} (hs : 1/5 < s) : outerWeight s = 1 := by
  unfold outerWeight tableWeight
  split_ifs <;> linarith

private theorem alpha_position (w : ℝ → ℝ) {s : ℝ} (hpure : 1/5<s → w s=1) (hs : 0 < s) (hs' : s ≤ 1) (p x : ℝ) :
    HasDerivAt (fun t => alpha w s t x)
      ((1-w s)*(-(1-s)/(2*s)) + w s*stripPositionDerivative s p x) p := by
  by_cases h : s ≤ 1/5
  · have hR := (((hasDerivAt_id p).const_sub s).const_mul (1-s)).div_const (2*s)
    have hD := hasDerivAt_strip_position hs p x
    simp only [alpha,ite_eq_left h]
    convert (hR.const_mul (1-w s)).add (hD.const_mul (w s)) using 1
    · rfl
    · ring
  · simp only [alpha,ite_eq_right h,ite_eq_left hs',hpure (lt_of_not_ge h),
      sub_self,zero_mul,one_mul,zero_add]
    exact hasDerivAt_strip_position hs p x

theorem slope_even (x : ℝ) : outerKappa (-x) = outerKappa x := by
  simp only [outerKappa,abs_neg]
  split <;> ring

theorem strip_position_sum {s : ℝ} (hs : 0 < s) (p q : ℝ) :
    stripPositionDerivative s p q + stripPositionDerivative s (s-p) (s-q) = stripTie s p q := by
  have he := profile_mirror (p-q)
  have hi := (primitive_pos hs).ne'
  simp only [stripPositionDerivative,stripTie,show s-p-(s-q) = -(p-q) by ring,
    sub_sub_cancel,slope_even]
  field_simp [hi]
  have h := congrArg (fun z : ℝ => z * outerPrimitive s) he
  change (outerProfile (p-q)+outerProfile (-(p-q)))*outerPrimitive s = (1/2)*outerPrimitive s at h
  nlinarith only [h]

theorem tangent_on_tie_for (w : ℝ → ℝ) {s : ℝ} (hpure : 1/5<s → w s=1) (hs : 0 < s) (hs' : s ≤ 1) (p q : ℝ) :
    HasDerivAt (fun t => stream w (t,s-t) (q,s-q)) ((1-w s)*(1-1/s)+w s*stripTie s p q) p := by
  have hleft := alpha_position w hpure hs hs' p q
  have hright := (alpha_position w hpure hs hs' (s-p) (s-q)).comp p ((hasDerivAt_id p).const_sub s)
  have hP := hleft.sub hright
  have hρ : 1/3 ≤ rho (q,s-q) := by dsimp [rho,sumValue]; linarith
  have hS : (fun t : ℝ => stream w (t,s-t) (q,s-q)) =
      (fun t => alpha w s t q-alpha w s (s-t) (s-q)) := by
    funext t
    simp only [stream,ite_eq_right hρ.not_gt,sumValue,add_sub_cancel]
  rw [hS]
  convert hP using 1
  · rfl
  · simp only [mul_neg,mul_one,sub_neg_eq_add]
    rw [show 1-1/s = -(1-s)/(2*s) + -(1-s)/(2*s) by field_simp [hs.ne']; ring]
    rw [← strip_position_sum hs]
    ring

theorem tangent_on_tie {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (p q : ℝ) :
    HasDerivAt (fun t => stream outerWeight (t,s-t) (q,s-q)) (blendedTie s p q) p :=
  tangent_on_tie_for outerWeight weight_pure hs hs' p q

/-- A classical partial trace at any differentiability point of the stream. -/
theorem field_sum_from_tangent (w : ℝ → ℝ) {s p q τ : ℝ}
    (hd : DifferentiableAt ℝ (fun h => stream w h (q,s-q)) (p,s-p))
    (H : HasDerivAt (fun t => stream w (t,s-t) (q,s-q)) τ p) :
    (field w (p,s-p) (q,s-q)).1+(field w (p,s-p) (q,s-q)).2=3*s/2-1+τ := by
  let D := fderiv ℝ (fun h => stream w h (q,s-q)) (p,s-p)
  have hD : HasFDerivAt (fun h : ℝ × ℝ => stream w h (q,s-q)) D (p,s-p) :=
    hd.hasFDerivAt
  have pathX : HasDerivAt (fun t : ℝ => (t,s-p)) (1,0) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p (s-p))
  have pathT : HasDerivAt (fun t : ℝ => (t,s-t)) (1,-1) p :=
    (hasDerivAt_id p).prodMk ((hasDerivAt_id p).const_sub s)
  have hx : HasDerivAt (fun t => stream w (t,s-p) (q,s-q)) (D (1,0)) p :=
    hD.comp_hasDerivAt_of_eq p pathX rfl
  have hy : HasDerivAt (fun t => stream w (p,t) (q,s-q)) (D (0,1)) (s-p) :=
    hD.comp_hasDerivAt_of_eq (s-p) ((hasDerivAt_const (s-p) p).prodMk (hasDerivAt_id (s-p))) rfl
  have ht : HasDerivAt (fun t => stream w (t,s-t) (q,s-q)) (D (1,-1)) p :=
    hD.comp_hasDerivAt_of_eq p pathT rfl
  have hm : D (1,-1) = D (1,0)-D (0,1) := by
    rw [← D.map_sub]
    congr 1
    ext <;> simp
  have hsl := ht.unique H
  rw [hm] at hsl
  simp only [field,hx.deriv,hy.deriv]
  linarith only [hsl]

theorem field_sum_on_tie {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (p q : ℝ)
    (hd : DifferentiableAt ℝ (fun h => stream outerWeight h (q,s-q)) (p,s-p)) :
    (field outerWeight (p,s-p) (q,s-q)).1 + (field outerWeight (p,s-p) (q,s-q)).2 =
      3*s/2-1 + blendedTie s p q :=
  field_sum_from_tangent outerWeight hd (tangent_on_tie hs hs' p q)

open MeasureTheory in
/-- Apply the general row floor with the tie trace evaluated for the actual field. -/
theorem field_floor_from_tie {s p q x : ℝ} (hZ : interfaceLevel ≤ s) (hs' : s ≤ 1)
    (hp : p ∈ Icc 0 s) (hq : q ∈ Icc 0 s) (hx : x ∈ Icc 0 q)
    (hd : DifferentiableAt ℝ (fun h => stream outerWeight h (q,s-q)) (p,s-p))
    (hF : AbsolutelyContinuousOnInterval
      (fun t => (field outerWeight (p,s-p) (t,s-q)).1) x q)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc x q),
      deriv (fun v => (field outerWeight (p,s-p) (v,s-q)).1) t ≤ 3/2)
    (hother : (field outerWeight (p,s-p) (q,s-q)).2 ≤ 3*(s-q)/2) :
    -interfaceInv ≤ (field outerWeight (p,s-p) (x,s-q)).1 := by
  have hs : 0 < s := by linarith [interfaceLevel_bounds.1]
  exact tie_row_floor (F := fun v => (field outerWeight (p,s-p) (v,s-q)).1)
    (s := s) (p := p) (q := q) (l := x) (endpoint := q)
    (other := (field outerWeight (p,s-p) (q,s-q)).2)
    hZ hs' hp.1 hp.2 hq.1 hq.2 hx.1 hx.2 hF hderiv hother
    (field_sum_on_tie hs hs' p q hd)

end
end
end ShiftedAuction.OuterField
