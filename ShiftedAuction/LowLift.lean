module
public import ShiftedAuction.TieTrace
public import ShiftedAuction.LowTie

/-! Both first partial derivatives of the low-level stream member and its
loser derivative. The last identity recovers the actual tie slack from
these partials before any positivity argument is used. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section

def lowLevel (s p x : ℝ) :=
  -bandProfile (p-x)+bandSlopeMagnitude (s-x)*bandTail s (s-p) +
    bandProfile (s-x)*(bandProfile (s-p)-bandProfile s/bandPrimitive s*bandPrimitive (s-p))/bandPrimitive s -
    bandProfile x*bandTail s p + (1-s)*bandProfile x*bandProfile s*bandPrimitive p/bandPrimitive s^2

def lowPosition (s p x : ℝ) :=
  bandProfile (p-x)-(1-s+p)*bandSlopeMagnitude (p-x)-
    (bandProfile (s-x)*bandProfile (s-p)+(1-s)*bandProfile x*bandProfile p)/bandPrimitive s

theorem hasDerivAt_low_member {S P : ℝ → ℝ} {t ds dp : ℝ} (hS : HasDerivAt S ds t)
    (hP : HasDerivAt P dp t) (hi : bandPrimitive (S t) ≠ 0) (x : ℝ) :
    HasDerivAt (fun z => stripMember (S z) (P z) x)
      (lowLevel (S t) (P t) x*ds + lowPosition (S t) (P t) x*dp) t := by
  have hI := (hasDerivAt_bandPrimitive _).comp t hS
  have he := (hasDerivAt_bandProfile _).comp t (hP.sub_const x)
  have hl := (hasDerivAt_bandProfile _).comp t (hS.sub_const x)
  have hT := (((hasDerivAt_bandPrimitive _).comp t (hS.sub hP)).div hI hi).const_sub 1
  have hQ := (((hasDerivAt_bandPrimitive _).comp t hP).div hI hi).const_sub 1
  have h := ((((hS.const_sub 1).add hP).mul he).sub (hl.mul hT)).add
    (((hS.const_sub 1).mul_const (bandProfile x)).mul hQ)
  convert h using 1
  · rfl
  · simp [lowLevel,lowPosition,bandTail]
    field_simp [hi]
    <;> ring

theorem hasDerivAt_low_level_loser {s p x : ℝ} (hi : bandPrimitive s ≠ 0) :
    HasDerivAt (lowLevel s p) (stripDensity s p x) x := by
  have he := (hasDerivAt_bandProfile (p-x)).comp x ((hasDerivAt_id x).const_sub p)
  have hk := (hasDerivAt_bandSlopeMagnitude (s-x)).comp x ((hasDerivAt_id x).const_sub s)
  have hu := (hasDerivAt_bandProfile (s-x)).comp x ((hasDerivAt_id x).const_sub s)
  have hx := hasDerivAt_bandProfile x
  have h₁ := he.neg.add (hk.mul_const (bandTail s (s-p)))
  have h₂ := (hu.mul_const (bandProfile (s-p)-bandProfile s/bandPrimitive s*bandPrimitive (s-p))).div_const (bandPrimitive s)
  have h₃ := (((hx.const_mul (1-s)).mul_const (bandProfile s)).mul_const (bandPrimitive p)).div_const (bandPrimitive s^2)
  have h := ((h₁.add h₂).sub (hx.mul_const (bandTail s p))).add h₃
  convert h using 1
  · rfl
  · simp [stripDensity]
    field_simp [hi]
    <;> ring

def blendLevel (s p x w dw : ℝ) :=
  (1-w)*(p/s^2-1)/2 + w*lowLevel s p x + dw*(stripMember s p x-radial s p)

def blendPosition (s p x w : ℝ) := (1-w)*(-(1-s)/(2*s))+w*lowPosition s p x

theorem hasDerivAt_radial_comp {S P : ℝ → ℝ} {t ds dp : ℝ} (hS : HasDerivAt S ds t)
    (hP : HasDerivAt P dp t) (hs : S t ≠ 0) :
    HasDerivAt (fun z => radial (S z) (P z))
      (((P t/(S t)^2-1)/2)*ds + (-(1-S t)/(2*S t))*dp) t := by
  have h := ((hS.const_sub 1).mul (hS.sub hP)).div (hS.const_mul 2)
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hs)
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply,Pi.mul_apply]
    field_simp [hs]
    <;> ring

theorem hasDerivAt_low_blend {S P W : ℝ → ℝ} {t ds dp dw : ℝ} (hS : HasDerivAt S ds t)
    (hP : HasDerivAt P dp t) (hW : HasDerivAt W dw (S t)) (hs : S t ≠ 0)
    (hi : bandPrimitive (S t) ≠ 0) (x : ℝ) :
    HasDerivAt (fun z => (1-W (S z))*radial (S z) (P z)+W (S z)*stripMember (S z) (P z) x)
      (blendLevel (S t) (P t) x (W (S t)) dw*ds + blendPosition (S t) (P t) x (W (S t))*dp) t := by
  have hw := hW.comp t hS
  have h := ((hw.const_sub 1).mul (hasDerivAt_radial_comp hS hP hs)).add
    (hw.mul (hasDerivAt_low_member hS hP hi x))
  convert h using 1
  · rfl
  · simp [blendLevel,blendPosition]
    ring

theorem hasDerivAt_blendLevel_loser {s : ℝ} (hi : bandPrimitive s ≠ 0) (p x w dw : ℝ) :
    HasDerivAt (fun z => blendLevel s p z w dw)
      (w*stripDensity s p x+dw*stripWeightDerivative s p x) x := by
  have hl := hasDerivAt_low_level_loser (p := p) (x := x) hi
  have he := (hasDerivAt_stripMember_loser s p x).sub_const (radial s p)
  have h := ((hl.const_mul w).const_add ((1-w)*(p/s^2-1)/2)).add (he.const_mul dw)
  convert h using 1 <;> first | rfl | ring

def lowFirst (s p x y w dw : ℝ) :=
  3*p/2-1/2-blendLevel s p x w dw+blendLevel s (s-p) y w dw+blendPosition s (s-p) y w

private theorem even_k (v : ℝ) : bandSlopeMagnitude (-v) = bandSlopeMagnitude v := by
  unfold bandSlopeMagnitude; ring

theorem low_first_tie_slack {s : ℝ} (hs : s ≠ 0) (hi : bandPrimitive s ≠ 0)
    (p q w dw : ℝ) :
    3*q/2-lowFirst s p q (s-q) w dw = mixingSlack s p q w dw := by
  unfold lowFirst blendLevel blendPosition lowLevel lowPosition stripMember radial
    mixingSlack radialSlack pureStripSlack tieCorrection
  have hm : bandProfile (-(p-q)) = 1/2-bandProfile (p-q) := by unfold bandProfile; ring
  simp only [sub_sub_cancel,show s-p-(s-q) = -(p-q) by ring,even_k,hm]
  unfold bandTail
  field_simp [hs,hi]
  ring

theorem low_first_backtrack {s p x e y w dw : ℝ} (hi : bandPrimitive s ≠ 0) (hx : x ≤ e)
    (hD : ∀ z ∈ Set.Icc x e, 0 ≤ 3/2+w*stripDensity s p z+dw*stripWeightDerivative s p z) :
    lowFirst s p e y w dw-3*(e-x)/2 ≤ lowFirst s p x y w dw := by
  let F := fun z => 3*z/2+blendLevel s p z w dw
  have H (z : ℝ) : HasDerivAt F (3/2+(w*stripDensity s p z+dw*stripWeightDerivative s p z)) z := by
    convert (((hasDerivAt_id z).const_mul (3:ℝ)).div_const 2).add (hasDerivAt_blendLevel_loser hi p z w dw) using 1
    · funext k
      simp [F]
      <;> ring
    · ring
  have Hm : MonotoneOn F (Set.Icc x e) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun z _ => (H z).continuousAt.continuousWithinAt)
      (fun z _ => (H z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(H z).deriv]
    linarith [hD z (interior_subset hz)]
  have h := Hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  dsimp [F] at h
  unfold lowFirst
  linarith only [h]

end
end
end ShiftedAuction.OuterField
