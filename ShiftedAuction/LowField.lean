module
public import ShiftedAuction.LowLift
public import ShiftedAuction.MiddleFloor

/-! Physical low-strip rows expressed in the polynomial coordinate formulas.
The active weight equals one above the last interpolation knot. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Filter Topology

def activeWeight (w : ℝ → ℝ) (s : ℝ) := if s ≤ 1/5 then w s else 1

private theorem P_band {v : ℝ} (h : v ∈ Ioo (-(1/3:ℝ)) (1/3)) : outerProfile v = bandProfile v := by
  rw [outerProfile,ite_eq_right (by linarith [h.1]),ite_eq_left h.2.le]

private theorem I_band {v : ℝ} (h : v ∈ Ioo (-(1/3:ℝ)) (1/3)) : outerPrimitive v = bandPrimitive v := by
  rw [outerPrimitive,ite_eq_right (by linarith [h.1]),ite_eq_left h.2.le]

private theorem alpha_low_near {S P : ℝ → ℝ} {t x : ℝ} (w : ℝ → ℝ)
    (hS : ContinuousAt S t) (hP : ContinuousAt P t) (hs : 0 < S t) (hs' : S t < 1/3)
    (hp : P t ∈ Icc 0 (S t)) (hx : x ∈ Icc 0 (S t)) :
    (fun z => alpha w (S z) (P z) x) =ᶠ[𝓝 t]
      (fun z => (1-activeWeight w (S z))*radial (S z) (P z)+activeWeight w (S z)*stripMember (S z) (P z) x) := by
  let B := Ioo (-(1/3:ℝ)) (1/3)
  have near (f : ℝ → ℝ) (hf : ContinuousAt f t) (hb : f t ∈ B) : ∀ᶠ v in 𝓝 t, f v ∈ B :=
    hf (Ioo_mem_nhds hb.1 hb.2)
  have core (z : ℝ) (hz : z ∈ Icc (-(S t)) (S t)) : z ∈ B :=
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hX := core x ⟨by linarith [hx.1],hx.2⟩
  have hst := near S hS (core _ ⟨by linarith,le_rfl⟩)
  have hpt := near P hP (core _ ⟨by linarith [hp.1],hp.2⟩)
  have hpx := near (fun z => P z-x) (hP.sub continuousAt_const) (core _ ⟨by linarith [hp.1,hx.2],by linarith [hp.2,hx.1]⟩)
  have hsx := near (fun z => S z-x) (hS.sub continuousAt_const) (core _ ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  have hsp := near (fun z => S z-P z) (hS.sub hP) (core _ ⟨by linarith [hp.2],by linarith [hp.1]⟩)
  filter_upwards [hst,hpt,hpx,hsx,hsp] with z hz₁ hz₂ hz₃ hz₄ hz₅
  have hd : strip (S z) (P z) x = stripMember (S z) (P z) x := by
    simp only [strip,stripMember,tail,bandTail,P_band hz₃,P_band hz₄,P_band hX,
      I_band hz₁,I_band hz₂,I_band hz₅]
  have htop : S z ≤ 1 := by linarith [hz₁.2]
  by_cases hc : S z ≤ 1/5
  · simp only [alpha,activeWeight,ite_eq_left hc,hd]
  · simp only [alpha,activeWeight,ite_eq_right hc,ite_eq_left htop,hd,sub_self,zero_mul,one_mul,zero_add]

theorem low_field_first (w : ℝ → ℝ) {s p x y dw : ℝ} (hs : 0 < s) (hs' : s < 1/3)
    (hp : p ∈ Icc 0 s) (hx : x ∈ Icc 0 s) (hy : y ∈ Icc 0 s)
    (hW : HasDerivAt (activeWeight w) dw s) :
    (field w (p,s-p) (x,y)).1 = lowFirst s p x y (activeWeight w s) dw := by
  have he : p+(s-p) = s := add_sub_cancel ..
  let S : ℝ → ℝ := fun z => p+z
  have hS : HasDerivAt S 1 (s-p) := (hasDerivAt_id (s-p)).const_add p
  have he' : S (s-p) = s := he
  have hρ : 1/3 ≤ rho (x,y) := by dsimp [rho,sumValue]; linarith [hx.2,hy.2]
  have hi := bandPrimitive_pos_small hs hs'.le
  have H (P : ℝ → ℝ) (v q dp : ℝ) (hP : HasDerivAt P dp (s-p))
      (hv : v ∈ Icc 0 s) (hq : q ∈ Icc 0 s) (hP₀ : P (s-p)=q) :
      HasDerivAt (fun z => alpha w (S z) (P z) v)
        (blendLevel s q v (activeWeight w s) dw + blendPosition s q v (activeWeight w s)*dp) (s-p) := by
    have hc := alpha_low_near (t := s-p) w hS.continuousAt hP.continuousAt
      (by simpa only [he'] using hs) (by simpa only [he'] using hs')
      (by simpa only [he',hP₀] using hq) (by simpa only [he'] using hv)
    have h := hasDerivAt_low_blend hS hP (by simpa only [he'] using hW)
      (by simpa only [he'] using hs.ne') (by simpa only [he'] using hi.ne') v
    rw [he',hP₀,mul_one] at h
    exact h.congr_of_eventuallyEq hc
  have ha := H (fun _ => p) x p 0 (hasDerivAt_const _ _) hx hp rfl
  have hb := H id y (s-p) 1 (hasDerivAt_id _) hy ⟨by linarith [hp.2],by linarith [hp.1]⟩ rfl
  have eqs : (fun z => stream w (p,z) (x,y)) =
      (fun z => alpha w (S z) p x-alpha w (S z) z y) := by
    funext z
    rw [stream,ite_eq_right hρ.not_gt]
    rfl
  change 3*p/2-1/2-deriv (fun z => stream w (p,z) (x,y)) (s-p) = _
  have hdiff := (ha.sub hb).deriv
  change deriv (fun z => alpha w (S z) p x-alpha w (S z) z y) (s-p) = _ at hdiff
  rw [eqs,hdiff]
  simp [lowFirst]
  <;> ring

theorem low_component_floor_of_signs {s p x y dw : ℝ} (hZ : interfaceLevel ≤ s) (hs' : s < 1/3)
    (hK : s ∉ interiorKnots) (hp : p ∈ Icc 0 s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ s)
    (hW : HasDerivAt (activeWeight outerWeight) dw s)
    (hD : ∀ z ∈ Icc x (s-y), 0 ≤ 3/2 + activeWeight outerWeight s*stripDensity s p z +
      dw*stripWeightDerivative s p z)
    (hM : 0 ≤ mixingSlack s (s-p) y (activeWeight outerWeight s) dw) :
    -interfaceInv ≤ (field outerWeight (p,s-p) (x,y)).1 := by
  have hs : 0 < s := by linarith [interfaceLevel_bounds.1]
  have hi := bandPrimitive_pos_small hs hs'.le
  let q := s-y
  have hq : q ∈ Icc 0 s := ⟨by dsimp [q]; linarith,by dsimp [q]; linarith⟩
  have hX : x ∈ Icc 0 s := ⟨hx,by linarith⟩
  have hY : y ∈ Icc 0 s := ⟨hy,by linarith⟩
  have hp' : s-p ∈ Icc 0 s := ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have hρ : rho (q,y) ≠ 0 := by dsimp [rho,sumValue,q]; linarith
  have hT := low_first_tie_slack hs.ne' hi.ne' (s-p) y (activeWeight outerWeight s) dw
  have hother : (field outerWeight (p,s-p) (q,y)).2 ≤ 3*y/2 := by
    rw [field_swap outerWeight _ _ hρ]
    change (field outerWeight (s-p,p) (y,q)).1 ≤ _
    have he := low_field_first outerWeight hs hs' hp' hY hq hW
    rw [sub_sub_cancel] at he
    rw [he]
    change lowFirst s (s-p) y (s-y) (activeWeight outerWeight s) dw ≤ _
    linarith only [hM,hT]
  have hsum := field_sum_on_regular_tie hs (by linarith) hK p q
  have hyq : s-q=y := by dsimp [q]; ring
  rw [hyq,low_field_first outerWeight hs hs' hp hq hY hW] at hsum
  have hrow := low_first_backtrack (p := p) (y := y) hi.ne' (by dsimp [q]; linarith : x ≤ q) hD
  rw [low_field_first outerWeight hs hs' hp hX hY hW]
  apply tie_ended_component_floor (s := s) (p := p) (q := q) (l := x) hZ (by linarith)
    hp.1 hp.2 hq.1 hq.2 hx
  linarith only [hother,hsum,hrow,hyq]

end
end
end ShiftedAuction.OuterField
