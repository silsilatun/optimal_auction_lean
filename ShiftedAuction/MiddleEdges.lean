module

public import ShiftedAuction.MiddleStrip

/-! The stream derivatives on top levels outside the corrected corner block.
The deficit on the right edge is compared with an explicitly positive quartic. -/

namespace ShiftedAuction.OuterField

@[expose] public section
noncomputable section
open Set Filter Topology

def topLevelDerivative (s p x : ℝ) : ℝ :=
  -outerProfile (p-x) + outerProfile (1-x)*topTailDerivative (2-s) (1-p)

def topPositionDerivative (s p x : ℝ) : ℝ :=
  outerProfile (p-x) + (1-s+p)*outerKappa (p-x)
    - (2-s)*outerProfile (1-x)*outerProfile (1-p)/outerPrimitive (2-s)

theorem hasDerivAt_top_level {s : ℝ} (hs : s < 2) (p x : ℝ) :
    HasDerivAt (fun z => top z p x) (topLevelDerivative s p x) s := by
  have hσ := (hasDerivAt_id s).const_sub 2
  have hi := (primitive_pos (sub_pos.mpr hs)).ne'
  have hI := (hasDerivAt_outerPrimitive (2-s)).comp s hσ
  have hq := ((hasDerivAt_const s (outerPrimitive (1-p))).div hI hi).const_sub 1
  have h := ((((hasDerivAt_id s).const_sub 1).add_const p).mul_const (outerProfile (p-x))).sub
    ((hσ.mul_const (outerProfile (1-x))).mul hq)
  convert h using 1
  · rfl
  · simp [topLevelDerivative,topTailDerivative,tail]
    field_simp [hi]
    <;> ring

/-- The derivative in the second winner coordinate of the second top-stream member;
both its level and position change with the coordinate. -/
theorem hasDerivAt_top_moving_position {a b : ℝ} (hs : a+b < 2) (x : ℝ) :
    HasDerivAt (fun y => top (a+y) y x)
      (topLevelDerivative (a+b) b x + topPositionDerivative (a+b) b x) b := by
  have hb := hasDerivAt_id b
  have hs' := hb.const_add a
  have hσ := hs'.const_sub 2
  have hi := (primitive_pos (sub_pos.mpr hs)).ne'
  have hp := (hasDerivAt_outerProfile (b-x)).comp b (hb.sub_const x)
  have hI := (hasDerivAt_outerPrimitive (2-(a+b))).comp b hσ
  have hIp := (hasDerivAt_outerPrimitive (1-b)).comp b (hb.const_sub 1)
  have hq := (hIp.div hI hi).const_sub 1
  have h := (((hs'.const_sub 1).add hb).mul hp).sub
    ((hσ.mul_const (outerProfile (1-x))).mul hq)
  convert h using 1
  · rfl
  · simp [topPositionDerivative,topLevelDerivative,topTailDerivative,tail]
    field_simp [hi]
    <;> ring

theorem top_field_first {h l : ℝ × ℝ} (w : ℝ → ℝ)
    (hlo : 1 < sumValue h) (hhi : sumValue h < 2) (hr : 1/3 ≤ rho l) :
    (field w h l).1 = 3*h.1/2-1/2
      + outerProfile (h.1-l.1) + (1-h.1)*outerKappa (h.2-l.2)
      - outerProfile (1-l.1)*topTailDerivative (2-sumValue h) (1-h.1)
      + outerProfile (1-l.2)*(topTailDerivative (2-sumValue h) (1-h.2)
        -(2-sumValue h)*outerProfile (1-h.2)/outerPrimitive (2-sumValue h)) := by
  have hh := ((hasDerivAt_top_level hhi h.1 l.1).comp h.2 ((hasDerivAt_id h.2).const_add h.1)).sub
    (hasDerivAt_top_moving_position hhi l.2)
  have hs : 1-h.1 < h.2 := by unfold sumValue at hlo; linarith
  have hstream : (fun y => stream w (h.1,y) l) =ᶠ[𝓝 h.2]
      (fun y => top (h.1+y) h.1 l.1 - top (h.1+y) y l.2) := by
    filter_upwards [lt_mem_nhds hs] with y hy
    have hy' : 1 < h.1+y := by linarith
    have hy'' : 1/5 < h.1+y := by linarith
    have ha (u z : ℝ) : alpha w (h.1+y) u z = top (h.1+y) u z := by
      rw [alpha,ite_eq_right hy''.not_ge,ite_eq_right hy'.not_ge]
    rw [stream,ite_eq_right hr.not_gt]
    change alpha w (h.1+y) h.1 l.1-alpha w (h.1+y) y l.2 = _
    rw [ha,ha]
  have hd := hh.congr_of_eventuallyEq hstream
  change 3*h.1/2-1/2 - deriv (fun y => stream w (h.1,y) l) h.2 = _
  rw [hd.deriv]
  simp [topLevelDerivative,topPositionDerivative,sumValue]
  ring

theorem profileSlope_mono : MonotoneOn outerKappa (Ici 0) := by
  have hband (z : ℝ) (hz : z ≤ 1/3) (hz' : 0 ≤ z) :
      outerKappa z = -bandSlopeMagnitude z := by
    rw [outerKappa, if_pos (abs_le.mpr ⟨by linarith,hz⟩)]
    unfold bandSlopeMagnitude
    ring
  have hmono : MonotoneOn (fun z => -bandSlopeMagnitude z) (Icc 0 (1/3:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun z _ => (hasDerivAt_bandSlopeMagnitude z).neg.continuousAt.continuousWithinAt)
      (fun z _ => (hasDerivAt_bandSlopeMagnitude z).neg.differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : z ∈ Icc 0 (1/3:ℝ) := interior_subset hz
    rw [((hasDerivAt_bandSlopeMagnitude z).neg).deriv, neg_neg]
    simpa only [profileSecond,ite_eq_left hz'.2] using profileSecond_nonneg hz'.1
  intro u hu v hv huv
  by_cases hv' : v ≤ 1/3
  · rw [hband u (huv.trans hv') hu, hband v hv' hv]
    exact hmono ⟨hu,huv.trans hv'⟩ ⟨hv,hv'⟩ huv
  · rw [show outerKappa v = 0 by
      rw [outerKappa,if_neg (fun ha => hv' (abs_le.mp ha).2)]]
    exact profileSlope_nonpos u

theorem primitive_plateau {x : ℝ} (hx : 1/3 ≤ x) : outerPrimitive x = 11/384 := by
  rcases hx.eq_or_lt with rfl | h
  · norm_num [outerPrimitive,bandPrimitive]
  · rw [outerPrimitive,ite_eq_right (show ¬x < -(1:ℝ)/3 by linarith),ite_eq_right h.not_ge]

theorem edge_quartic (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ 4*y^4+37*y^3+9*y^2-68*y+40 := by
  have h : 0 ≤ 4*y^4 + 37*(y-3/5)^2*(y+6/5) + 9*(y-701/450)^2 + 48959/22500 :=
    by positivity
  nlinarith only [h]

theorem edge_lower_polynomial {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/3) :
    0 ≤ outerProfile (-u) - 3*u/2 - (1-outerPrimitive u/(11/384))/4 + u*outerKappa u := by
  have hm := profile_mirror u
  have hband : outerProfile u = bandProfile u := by
    rw [outerProfile,ite_eq_right (show ¬u < -(1:ℝ)/3 by linarith),ite_eq_left hu']
  rw [hband] at hm
  have hP : outerProfile (-u) = 1/2-bandProfile u := by linarith only [hm]
  rw [hP,outerPrimitive,if_neg (show ¬u < -(1:ℝ)/3 by linarith),if_pos hu',
    outerKappa,if_pos (abs_le.mpr ⟨by linarith,hu'⟩)]
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 3*u by positivity)
    (show 0 ≤ 1-3*u by linarith)) (edge_quartic (3*u) (by positivity))
  unfold bandProfile bandPrimitive
  nlinarith only [h]

/-- Actual right-edge coefficient for 1 < h₁+h₂ ≤ 5/3, outside the top block.
The lower level 1 has two incident branches and uses their one-sided traces. -/
theorem middle_right_edge {h : ℝ × ℝ} {t : ℝ} (w : ℝ → ℝ)
    (hs : 1 < sumValue h) (hs' : sumValue h ≤ 5/3) (hl : 1+t ≤ sumValue h)
    (hu : h.1 ≤ 1) (hu' : 1 ≤ h.1+1/3) :
    0 ≤ (field w h (1,t)).1-1 := by
  have hσ : 1/3 ≤ 2-sumValue h := by linarith
  have hρ : 1/3 ≤ 1-t := by linarith
  have hr : 1/3 ≤ rho (1,t) := by simp [rho,sumValue]; linarith
  have hue : 1-h.1 ≤ h.2-t := by unfold sumValue at hl; linarith
  have hk := mul_le_mul_of_nonneg_left
    (profileSlope_mono (sub_nonneg.mpr hu) ((sub_nonneg.mpr hu).trans hue) hue) (sub_nonneg.mpr hu)
  have hpol := edge_lower_polynomial (sub_nonneg.mpr hu) (by linarith)
  rw [top_field_first w hs (by linarith) hr]
  simp only [profile_zero_on_plateau hρ, profile_zero_on_plateau hσ, topTailDerivative,tail,
    primitive_plateau hσ, mul_zero,zero_div,add_zero,zero_mul,sub_self,
    show outerProfile 0 = 1/4 by norm_num [outerProfile,bandProfile],
    show h.1-1 = -(1-h.1) by ring]
  linarith only [hpol,hk]

end
end
end ShiftedAuction.OuterField
