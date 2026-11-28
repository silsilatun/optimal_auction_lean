module
public import ShiftedAuction.MiddleField
public import ShiftedAuction.SmoothOuter

/-! The common finite-reserve floor on every middle-strip loser row. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set

theorem field_swap (w : ℝ → ℝ) (h l : ℝ × ℝ) (hρ : rho l ≠ 0) :
    (field w h l).2 = (field w h.swap l.swap).1 := by
  have H : (fun x => stream w (x,h.2) l) = -(fun x => stream w (h.2,x) l.swap) := by
    funext x
    have hmirror := stream_mirror w (x,h.2) l hρ
    change stream w (h.2,x) l.swap = -stream w (x,h.2) l at hmirror
    change _ = -stream w (h.2,x) l.swap
    rw [hmirror,neg_neg]
  change 3*h.2/2-1/2+deriv (fun x => stream w (x,h.2) l) h.1 =
    3*h.2/2-1/2-deriv (fun x => stream w (h.2,x) l.swap) h.1
  rw [H,deriv.neg]
  rfl

theorem middle_face_value (w : ℝ → ℝ) {s p y : ℝ} (hs : 1/3 ≤ s) (hs' : s < 1)
    (hp : p ∈ Icc 0 s) (hy : 0 ≤ y) (hface : p+1/3+y ≤ s) :
    (field w (p,s-p) (p+1/3,y)).1 = 3*p/2 := by
  have he : sumValue (p,s-p) = s := by simp [sumValue]
  have hr : 1/3 ≤ rho (p+1/3,y) := by dsimp [rho,sumValue]; linarith
  have h1 : 1/3 ≤ s-p := by linarith
  have h2 : 1/3 ≤ s-p-y := by linarith
  have h3 : 1/3 ≤ s-y := by linarith [hp.1]
  have h4 : 1/3 ≤ p+1/3 := by linarith [hp.1]
  have ht : tail s (s-p) = 0 := by rw [tail,primitive_plateau hs,primitive_plateau h1]; norm_num
  rw [middle_field_first w (by rwa [he]) (by rwa [he]) hr,he]
  simp only [stripLevelDerivative,stripPositionDerivative,show p-(p+1/3) = -(1/3:ℝ) by ring,
    show outerProfile (-(1/3:ℝ)) = 1/2 by norm_num [outerProfile,bandProfile],
    profile_zero_on_plateau h1,profile_zero_on_plateau h2,profile_zero_on_plateau h3,
    profile_zero_on_plateau h4,slope_zero_on_plateau h2,slope_zero_on_plateau h3,
    ht,sub_sub_cancel,mul_zero,zero_mul,zero_div]
  ring

theorem middle_transport (w : ℝ → ℝ) {s p x y e : ℝ} (hs : 1/3 ≤ s) (hs' : s < 1)
    (hp : p ∈ Icc 0 s) (hy : 0 ≤ y) (hx : x ∈ Icc 0 e) (he : e+y ≤ s) :
    (field w (p,s-p) (e,y)).1-3*(e-x)/2 ≤ (field w (p,s-p) (x,y)).1 := by
  have hS : sumValue (p,s-p) = s := by simp [sumValue]
  have hr (v : ℝ) (hv : v ≤ e) : 1/3 ≤ rho (v,y) := by dsimp [rho,sumValue]; linarith
  rw [middle_field_first w (by rwa [hS]) (by rwa [hS]) (hr e le_rfl),
    middle_field_first w (by rwa [hS]) (by rwa [hS]) (hr x hx.2),hS]
  have hE : e ∈ Icc 0 s := ⟨hx.1.trans hx.2,by linarith⟩
  have hm := row_monotone hs hp (show x ∈ Icc 0 s from ⟨hx.1,hx.2.trans hE.2⟩) hE hx.2
  dsimp only at hm
  linarith only [hm]

theorem middle_component_floor {s p x y : ℝ} (hs : 1/3 ≤ s) (hs' : s < 1)
    (hp : p ∈ Icc 0 s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ s)
    (hf₁ : x ≤ p+1/3) (hf₂ : y ≤ s-p+1/3) :
    -interfaceInv ≤ (field outerWeight (p,s-p) (x,y)).1 := by
  by_cases hface : p+1/3+y ≤ s
  · have H := middle_transport outerWeight hs hs' hp hy ⟨hx,hf₁⟩ hface
    rw [middle_face_value outerWeight hs hs' hp hy hface] at H
    linarith [interfaceInv_bounds.1]
  let q := s-y
  have hq : q ∈ Icc 0 s := ⟨by dsimp [q]; linarith,by dsimp [q]; linarith⟩
  have hmirror : |(s-p)-(s-q)| ≤ 1/3 := by dsimp [q]; rw [abs_le]; constructor <;> linarith
  have hm := middle_tie_component_le outerWeight hs hs'
    (show s-p ∈ Icc 0 s from ⟨by linarith [hp.2],by linarith [hp.1]⟩)
    (show s-q ∈ Icc 0 s from ⟨by linarith [hq.2],by linarith [hq.1]⟩) hmirror
  simp only [sub_sub_cancel] at hm
  have hρ : rho (q,s-q) ≠ 0 := by dsimp [rho,sumValue]; linarith
  have hM : (field outerWeight (p,s-p) (q,s-q)).2 ≤ 3*(s-q)/2 := by
    rw [field_swap outerWeight _ _ hρ]
    exact hm
  have hK : s ∉ interiorKnots := by
    simp only [interiorKnots,Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hsum := field_sum_on_regular_tie (by linarith : 0 < s) hs' hK p q
  have hb := middle_transport outerWeight hs hs' hp hy
    (show x ∈ Icc 0 q from ⟨hx,by dsimp [q]; linarith⟩) (by dsimp [q]; linarith : q+y ≤ s)
  have hyq : s-q = y := by dsimp [q]; ring
  rw [hyq] at hM hsum
  apply tie_ended_component_floor (s := s) (p := p) (q := q) (l := x)
    (by linarith [interfaceLevel_bounds.2]) hs'.le hp.1 hp.2 hq.1 hq.2 hx
  linarith only [hM,hsum,hb,hyq]

end
end
end ShiftedAuction.OuterField
