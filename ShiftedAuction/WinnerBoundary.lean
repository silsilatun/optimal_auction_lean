module
public import ShiftedAuction.MiddleFloor

/-! Normal components on the outside of the winning polygon. The
axis formulas follow by differentiating only along the boundary, including
when the level lies inside a transition interval. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Filter Set Topology

private theorem axis_stream_low (w : ℝ → ℝ) {t : ℝ} (ht : 0<t) (ht' : t≤1)
    (l : ℝ × ℝ) (hr : 1/3 ≤ rho l) : stream w (0,t) l=(1-t)/2 := by
  have hI := (primitive_pos ht).ne'
  have h₀ : radial t 0=(1-t)/2 := by unfold radial; field_simp [ht.ne']; ring
  have h₁ : radial t t=0 := by simp [radial]
  simp only [stream,ite_eq_right hr.not_gt,sumValue,zero_add,alpha,ite_eq_left ht',
    strip_left hI,strip_right hI,h₀,h₁]
  split_ifs <;> ring

theorem winner_left_normal (w : ℝ → ℝ) {t : ℝ} (ht : 0<t) (ht' : t<1)
    (l : ℝ × ℝ) (hr : 1/3≤rho l) : (field w (0,t) l).1=0 := by
  have he : (fun z => stream w (0,z) l) =ᶠ[𝓝 t] (fun z => (1-z)/2) := by
    filter_upwards [lt_mem_nhds ht,gt_mem_nhds ht'] with z hz hZ
    exact axis_stream_low w hz hZ.le l hr
  have H := (((hasDerivAt_id t).const_sub (1:ℝ)).div_const 2).congr_of_eventuallyEq he
  change 3*0/2-1/2-deriv (fun z => stream w (0,z) l) t=0
  rw [H.deriv]
  norm_num

private theorem axis_stream_high (w : ℝ → ℝ) {t : ℝ} (ht : 0<t) (ht' : t<1)
    (l : ℝ × ℝ) : stream w (1,t) l=0 := by
  have hI := (primitive_pos (show 0<2-(1+t) by linarith)).ne'
  have h₁ := top_left hI l.2
  rw [show 1+t-1=t by ring] at h₁
  simp only [stream,sumValue,alpha,ite_eq_right (show ¬1+t≤1/5 by linarith),
    ite_eq_right (show ¬1+t≤1 by linarith),top_right,h₁,(correction_axes l t).1,
    mul_zero,sub_zero,add_zero,ite_self]

theorem winner_right_normal (w : ℝ → ℝ) {t : ℝ} (ht : 0<t) (ht' : t<1)
    (l : ℝ × ℝ) : (field w (1,t) l).1=1 := by
  have he : (fun z => stream w (1,z) l) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [lt_mem_nhds ht,gt_mem_nhds ht'] with z hz hZ
    exact axis_stream_high w hz hZ l
  change 3*1/2-1/2-deriv (fun z => stream w (1,z) l) t=1
  rw [((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he).deriv]
  norm_num

theorem winner_bottom_normal (w : ℝ → ℝ) {t : ℝ} (ht : 0<t) (ht' : t<1)
    (l : ℝ × ℝ) (hr : 1/3≤rho l) : (field w (t,0) l).2=0 := by
  rw [field_swap w _ _ (by linarith : rho l≠0)]
  apply winner_left_normal w ht ht'
  simpa [rho,sumValue,add_comm] using hr

theorem winner_upper_normal (w : ℝ → ℝ) {t : ℝ} (ht : 0<t) (ht' : t<1)
    (l : ℝ × ℝ) (hr : rho l ≠ 0) : (field w (t,1) l).2=1 := by
  rw [field_swap w _ _ hr]
  exact winner_right_normal w ht ht' l.swap

theorem top_face_normal (w : ℝ → ℝ) {a b y : ℝ}
    (hs : 1<a+b) (ha : a+1/3≤1) (hb : b≤1) (h : a+1/3+y≤a+b) :
    (field w (a,b) (a+1/3,y)).1 = 3*a/2 := by
  have hσ : 1/3≤2-(a+b) := by linarith
  have hr : 1/3≤rho (a+1/3,y) := by unfold rho sumValue; dsimp; linarith
  have ht : topTailDerivative (2-(a+b)) (1-a)=0 := by
    simp [topTailDerivative,tail,primitive_plateau hσ,primitive_plateau (by linarith : 1/3≤1-a),
      profile_zero_on_plateau hσ]
  have hK := slope_zero_on_plateau (by linarith : 1/3≤b-y)
  have hP := profile_zero_on_plateau (by linarith : 1/3≤1-y)
  rw [top_field_first w (show 1<sumValue (a,b) from hs) (show sumValue (a,b)<2 by
    unfold sumValue; dsimp; linarith) hr]
  simp only [sumValue,show a-(a+1/3)=-(1/3:ℝ) by ring,
    show outerProfile (-(1/3:ℝ))=1/2 by norm_num [outerProfile,bandProfile],hK,hP,ht]
  ring

theorem winner_first_face (w : ℝ → ℝ) {a b y : ℝ} (h₀ : 0≤a) (hy : 0≤y)
    (ha : a+1/3≤1) (hb : b≤1) (h : a+1/3+y≤a+b) (h₁ : a+b≠1) :
    (field w (a,b) (a+1/3,y)).1=3*a/2 := by
  rcases lt_or_gt_of_ne h₁ with hs | hs
  · have H := middle_face_value w (show 1/3≤a+b by linarith) hs
      (show a∈Icc 0 (a+b) from ⟨h₀,by linarith⟩) hy h
    simpa using H
  · exact top_face_normal w hs ha hb h

theorem winner_second_face (w : ℝ → ℝ) {a b x : ℝ} (hb₀ : 0≤b) (hx : 0≤x)
    (hb : b+1/3≤1) (ha : a≤1) (h : x+(b+1/3)≤a+b) (h₁ : a+b≠1) :
    (field w (a,b) (x,b+1/3)).2=3*b/2 := by
  have hr : rho (x,b+1/3) ≠ 0 := by unfold rho sumValue; dsimp; linarith
  rw [field_swap w _ _ hr]
  exact winner_first_face (a:=b) (b:=a) w hb₀ hx hb ha (by linarith) (by rwa [add_comm])

end
end
end ShiftedAuction.OuterField
