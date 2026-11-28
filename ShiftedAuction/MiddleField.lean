module

public import ShiftedAuction.MiddleTie
public import ShiftedAuction.TieTrace
public import Mathlib.Order.Monotone.Union

/-! The first component on the middle strip, its tie slack, and its value
back along the row. All component expressions refer to the actual stream. -/

namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Filter Topology

def stripLevelDerivative (s p x : ℝ) :=
  -outerProfile (p-x)-outerKappa (s-x)*tail s (s-p) +
    outerProfile (s-x)*outerProfile (s-p)/outerPrimitive s - outerProfile x*tail s p

theorem hasDerivAt_strip_comp {S P : ℝ → ℝ} {t ds dp : ℝ}
    (hS : HasDerivAt S ds t) (hP : HasDerivAt P dp t) (hs : 1/3 ≤ S t) (x : ℝ) :
    HasDerivAt (fun z => strip (S z) (P z) x)
      (stripLevelDerivative (S t) (P t) x * ds + stripPositionDerivative (S t) (P t) x * dp) t := by
  have hI := (hasDerivAt_outerPrimitive _).comp t hS
  have hi := (primitive_pos (by linarith : 0 < S t)).ne'
  have he := (hasDerivAt_outerProfile _).comp t (hP.sub_const x)
  have hl := (hasDerivAt_outerProfile _).comp t (hS.sub_const x)
  have hT := (((hasDerivAt_outerPrimitive _).comp t (hS.sub hP)).div hI hi).const_sub 1
  have hQ := (((hasDerivAt_outerPrimitive _).comp t hP).div hI hi).const_sub 1
  have h := ((((hS.const_sub 1).add hP).mul he).sub (hl.mul hT)).add
    (((hS.const_sub 1).mul_const (outerProfile x)).mul hQ)
  convert h using 1
  · rfl
  · simp [stripLevelDerivative,stripPositionDerivative,tail,profile_zero_on_plateau hs]
    field_simp [hi]
    <;> ring

theorem middle_field_first (w : ℝ → ℝ) {h l : ℝ × ℝ} (hs : 1/3 ≤ sumValue h)
    (hs' : sumValue h < 1) (hr : 1/3 ≤ rho l) :
    (field w h l).1 = 3*h.1/2-1/2 - stripLevelDerivative (sumValue h) h.1 l.1 +
      stripLevelDerivative (sumValue h) h.2 l.2 + stripPositionDerivative (sumValue h) h.2 l.2 := by
  have hS := (hasDerivAt_id h.2).const_add h.1
  have hsl := hasDerivAt_strip_comp hS (hasDerivAt_const h.2 h.1) hs l.1
  have hsr := hasDerivAt_strip_comp hS (hasDerivAt_id h.2) hs l.2
  have hlo : 1/5-h.1 < h.2 := by unfold sumValue at hs; linarith
  have hhi : h.2 < 1-h.1 := by unfold sumValue at hs'; linarith
  have heq : (fun y => stream w (h.1,y) l) =ᶠ[𝓝 h.2]
      (fun y => strip (h.1+y) h.1 l.1-strip (h.1+y) y l.2) := by
    filter_upwards [lt_mem_nhds hlo,gt_mem_nhds hhi] with y hY hy
    have ha (u z : ℝ) : alpha w (h.1+y) u z = strip (h.1+y) u z := by
      rw [alpha,ite_eq_right (show ¬h.1+y ≤ 1/5 by linarith),ite_eq_left (show h.1+y ≤ 1 by linarith)]
    rw [stream,ite_eq_right hr.not_gt]
    change alpha w (h.1+y) h.1 l.1-alpha w (h.1+y) y l.2 = _
    rw [ha,ha]
  have hd := (hsl.sub hsr).congr_of_eventuallyEq heq
  change 3*h.1/2-1/2-deriv (fun y => stream w (h.1,y) l) h.2 = _
  rw [hd.deriv]
  simp [sumValue]
  <;> ring

theorem middle_slack_actual (w : ℝ → ℝ) {s : ℝ} (hs : 1/3 ≤ s) (hs' : s < 1)
    (p q : ℝ) :
    3*q/2 - (field w (p,s-p) (q,s-q)).1 = stripEndSlack s p q := by
  have he : sumValue (p,s-p) = s := by simp [sumValue]
  have hr : 1/3 ≤ rho (q,s-q) := by dsimp [rho,sumValue]; linarith
  rw [middle_field_first w (by rwa [he]) (by rwa [he]) hr,he]
  simp only [stripEndSlack,tieBase,stripLevelDerivative,stripPositionDerivative,
    show s-p-(s-q) = -(p-q) by ring,sub_sub_cancel,slope_even]
  ring

theorem middle_tie_component_le (w : ℝ → ℝ) {s p q : ℝ} (hs : 1/3 ≤ s) (hs' : s < 1)
    (hp : p ∈ Icc 0 s) (hq : q ∈ Icc 0 s) (hd : |p-q| ≤ 1/3) :
    (field w (p,s-p) (q,s-q)).1 ≤ 3*q/2 := by
  rw [← sub_nonneg, middle_slack_actual w hs hs']
  exact middle_strip_end hs hs'.le hp.1 hp.2 hq.1 hq.2 hd

theorem slope_continuous : Continuous outerKappa := by
  unfold outerKappa
  apply continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop)
  intro x hx
  rcases abs_choice x with h | h
  · rw [h] at hx
    norm_num [hx]
  · rw [h] at hx
    have hx' : x = -(1/3:ℝ) := by linarith
    norm_num [hx']

theorem derivative_row {s p x : ℝ} (hx : x ≤ s) (hcut : s-x ≠ 1/3) :
    HasDerivAt (stripLevelDerivative s p) (middleMixed s p x) x := by
  have he := (hasDerivAt_outerProfile (p-x)).comp x ((hasDerivAt_id x).const_sub p)
  have hk := (hasDerivAt_profileSlope (sub_nonneg.mpr hx) hcut).comp x ((hasDerivAt_id x).const_sub s)
  have hP := (hasDerivAt_outerProfile (s-x)).comp x ((hasDerivAt_id x).const_sub s)
  have h := ((he.neg.sub (hk.mul_const (tail s (s-p)))).add
    ((hP.mul_const (outerProfile (s-p))).div_const (outerPrimitive s))).sub
      ((hasDerivAt_outerProfile x).mul_const (tail s p))
  convert h using 1
  · rfl
  · simp [middleMixed]
    ring

theorem row_monotone {s p : ℝ} (hs : 1/3 ≤ s) (hp : p ∈ Icc 0 s) :
    MonotoneOn (fun x => 3*x/2+stripLevelDerivative s p x) (Icc 0 s) := by
  let F := fun x => 3*x/2+stripLevelDerivative s p x
  have hP : Continuous outerProfile := continuous_iff_continuousAt.mpr
    (fun z => (hasDerivAt_outerProfile z).continuousAt)
  have hK : Continuous outerKappa := slope_continuous
  have hF : Continuous F := by
    dsimp [F,stripLevelDerivative]
    fun_prop (disch := assumption)
  have onPiece (a b : ℝ) (hab : b ≤ s) (hc : b ≤ s-1/3 ∨ s-1/3 ≤ a) :
      MonotoneOn F (Icc a b) := by
    have hD (x : ℝ) (hx : x ∈ interior (Icc a b)) :
        HasDerivAt F (3/2+middleMixed s p x) x := by
      rw [interior_Icc] at hx
      have hcut : s-x ≠ 1/3 := by rcases hc with h | h <;> linarith [hx.1,hx.2]
      have hd := derivative_row (x := x) (p := p) (hx.2.le.trans hab) hcut
      convert (((hasDerivAt_id x).const_mul (3:ℝ)).div_const 2).add hd using 1
      · funext v
        simp [F]
        <;> ring
      · ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hF.continuousOn
      (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hD x hx).deriv]
    have h := middle_row_deficit hs hp.1 hp.2 ((interior_subset hx).2.trans hab)
    linarith
  have hA : 0 ≤ s-1/3 := sub_nonneg.mpr hs
  have hB : s-1/3 ≤ s := by linarith
  rw [← Icc_union_Icc_eq_Icc hA hB]
  exact (onPiece 0 (s-1/3) hB (Or.inl le_rfl)).union_right
    (onPiece (s-1/3) s le_rfl (Or.inr le_rfl)) (isGreatest_Icc hA) (isLeast_Icc hB)

/-- The actual first component at any point on the row is bounded below
by its tie value minus 3/2 times the remaining row length. -/
theorem middle_actual_row (w : ℝ → ℝ) {s p q x : ℝ} (hs : 1/3 ≤ s) (hs' : s < 1)
    (hp : p ∈ Icc 0 s) (hq : q ∈ Icc 0 s) (hx : x ∈ Icc 0 q) :
    (field w (p,s-p) (q,s-q)).1 - 3*(q-x)/2 ≤ (field w (p,s-p) (x,s-q)).1 := by
  have he : sumValue (p,s-p) = s := by simp [sumValue]
  have hr (v : ℝ) (hv : v ≤ q) : 1/3 ≤ rho (v,s-q) := by dsimp [rho,sumValue]; linarith
  rw [middle_field_first w (by rwa [he]) (by rwa [he]) (hr q le_rfl),
      middle_field_first w (by rwa [he]) (by rwa [he]) (hr x hx.2),he]
  have hm := row_monotone hs hp (show x ∈ Icc 0 s from ⟨hx.1,hx.2.trans hq.2⟩) hq hx.2
  dsimp only at hm
  linarith only [hm]

end
end
end ShiftedAuction.OuterField
