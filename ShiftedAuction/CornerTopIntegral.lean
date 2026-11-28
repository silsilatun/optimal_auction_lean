import ShiftedAuction.CornerPolygon
import ShiftedAuction.CornerLowTop
import ShiftedAuction.CornerSquare
import ShiftedAuction.MiddleField
import Mathlib.Tactic

/-! The exterior winner identity above level one for a low opponent. -/
namespace ShiftedAuction.Boundary
noncomputable section
open MeasureTheory Set OuterField
open scoped NNReal

private def topEntry (a b x y : ℝ) :=
  3*x/2-1/2+outerProfile (x-a)+(1-x)*outerKappa (y-b)

private def topDeriv (a b x y : ℝ) :=
  3/2+outerKappa (x-a)-outerKappa (y-b)

private theorem topEntry_deriv (a b x y : ℝ) :
    HasDerivAt (fun t => topEntry a b t y) (topDeriv a b x y) x := by
  have hP := (hasDerivAt_outerProfile (x-a)).comp x ((hasDerivAt_id x).sub_const a)
  have H := (((((hasDerivAt_id x).const_mul 3).div_const 2).sub_const (1/2)).add hP).add
    (((hasDerivAt_id x).const_sub 1).mul_const (outerKappa (y-b)))
  exact H.congr_deriv (by dsimp [topDeriv]; ring)

private theorem topEntry_AC (a b y : ℝ) (u v : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => topEntry a b t y) u v := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  apply ContDiff.contDiffOn
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (topEntry_deriv a b t y).differentiableAt, ?_⟩
  have he : deriv (fun t => topEntry a b t y) = fun t => topDeriv a b t y :=
    funext (fun t => (topEntry_deriv a b t y).deriv)
  rw [he]
  exact (continuous_const.add (slope_continuous.comp (continuous_id.sub continuous_const))).sub continuous_const

private theorem aboveOne_vertical :
    aboveLevel 1 = verticalCell 0 1 (fun x => 1-x) (fun _ => 1) := by
  ext q
  change ((0 ≤ q.1 ∧ q.1 ≤ 1) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) ∧ 1 < q.1+q.2 ↔
    (0 < q.1 ∧ q.1 ≤ 1) ∧ 1-q.1 < q.2 ∧ q.2 ≤ 1
  constructor
  · rintro ⟨⟨⟨hx₀,hx₁⟩,hy₀,hy₁⟩,hs⟩
    exact ⟨⟨by linarith,hx₁⟩,by linarith,hy₁⟩
  · rintro ⟨⟨hx₀,hx₁⟩,hlo,hy₁⟩
    exact ⟨⟨⟨hx₀.le,hx₁⟩,by linarith,hy₁⟩,by linarith⟩

private theorem aboveOne_horizontal :
    aboveLevel 1 = Prod.swap ⁻¹' verticalCell 0 1 (fun x => 1-x) (fun _ => 1) := by
  ext q
  change ((0 ≤ q.1 ∧ q.1 ≤ 1) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) ∧ 1 < q.1+q.2 ↔
    (0 < q.2 ∧ q.2 ≤ 1) ∧ 1-q.2 < q.1 ∧ q.1 ≤ 1
  constructor
  · rintro ⟨⟨⟨hx₀,hx₁⟩,hy₀,hy₁⟩,hs⟩
    exact ⟨⟨by linarith,hy₁⟩,by linarith,hx₁⟩
  · rintro ⟨⟨hy₀,hy₁⟩,hlo,hx₁⟩
    exact ⟨⟨⟨by linarith,hx₁⟩,hy₀.le,hy₁⟩,by linarith⟩

/-- Normal flux of the low-opponent top branch along the diagonal level
one. The same expression is approached from the strip below. -/
def lowTopLine (l : ℝ × ℝ) (x : ℝ) :=
  topEntry l.1 l.2 x (1-x) + topEntry l.2 l.1 (1-x) x

theorem low_top_winner_balance (weight : ℝ → ℝ) {l : ℝ × ℝ}
    (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2) (hl : sumValue l ≤ 1/3)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    IntegrableOn (fun q => fderiv ℝ v q (field weight q l)) (aboveLevel 1) ∧
    (∫ q in aboveLevel 1, (fderiv ℝ v q) (field weight q l)) =
      (∫ x in (0:ℝ)..1, v (x,1)) + (∫ y in (0:ℝ)..1, v (1,y)) -
      (∫ x in (0:ℝ)..1, lowTopLine l x * v (x,1-x)) - 3*∫ q in aboveLevel 1, v q := by
  let P := fun q : ℝ × ℝ => topEntry l.1 l.2 q.1 q.2
  let Q := fun q : ℝ × ℝ => topEntry l.2 l.1 q.2 q.1
  let D₁ := fun q : ℝ × ℝ => topDeriv l.1 l.2 q.1 q.2
  let D₂ := fun q : ℝ × ℝ => topDeriv l.2 l.1 q.2 q.1
  have hp : Continuous outerProfile := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_outerProfile x).continuousAt)
  have hk := slope_continuous
  have hP : Continuous P := by dsimp [P,topEntry]; fun_prop
  have hQ : Continuous Q := by dsimp [Q,topEntry]; fun_prop
  have hD₁ : Continuous D₁ := by dsimp [D₁,topDeriv]; fun_prop
  have hD₂ : Continuous D₂ := by dsimp [D₂,topDeriv]; fun_prop
  have hC : IsCompact bidSquare := isCompact_Icc.prod isCompact_Icc
  have hO : aboveLevel 1 ⊆ bidSquare := inter_subset_left
  have hsub : verticalCell 0 1 (fun x => 1-x) (fun _ => 1) ⊆ bidSquare := aboveOne_vertical ▸ hO
  have hle (x : ℝ) (hx : x ∈ Ioc 0 1) : 1-x ≤ (1:ℝ) := by linarith [hx.1]
  have hlower : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  have ver := verticalFlux (lo := fun x : ℝ => 1-x) (hi := fun _ => 1)
    hv (show (0:ℝ) ≤ 1 by norm_num) hlower continuous_const hle hQ hD₂
    (fun x _ => topEntry_AC _ _ x _ _) (fun x _ y _ => (topEntry_deriv _ _ y x).deriv) hC hsub
  have hor := horizontalFlux (lo := fun x : ℝ => 1-x) (hi := fun _ => 1)
    hv (show (0:ℝ) ≤ 1 by norm_num) hlower continuous_const hle hP hD₁
    (fun y _ => topEntry_AC _ _ y _ _) (fun y _ x _ => (topEntry_deriv _ _ x y).deriv) hC hsub
  rw [← aboveOne_vertical] at ver
  rw [← aboveOne_horizontal] at hor
  have mO : MeasurableSet (aboveLevel 1) := (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  have eqF : (fun q => (fderiv ℝ v q) (field weight q l)) =ᵐ[volume.restrict (aboveLevel 1)]
      fun q => P q*partialX v q + Q q*partialY v q := by
    filter_upwards [ae_restrict_mem mO] with q hq
    rw [low_top_field weight hl₁ hl₂ hl (show 1 < sumValue q from hq.2)]
    change (fderiv ℝ v q) (P q,Q q) = _
    rw [show (P q,Q q) = P q • ((1,0) : ℝ × ℝ) + Q q • ((0,1) : ℝ × ℝ) by
      ext <;> simp, map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rfl
  have iP : IntegrableOn (fun q => P q*partialX v q) (aboveLevel 1) :=
    (weighted_gradient_integrable hv hP (1,0) hC).mono_set hO
  have iQ : IntegrableOn (fun q => Q q*partialY v q) (aboveLevel 1) :=
    (weighted_gradient_integrable hv hQ (0,1) hC).mono_set hO
  refine ⟨(iP.add iQ).congr_fun_ae eqF.symm,?_⟩
  have eqn := integral_congr_ae eqF
  have iD₁ : IntegrableOn (fun q => D₁ q*v q) (aboveLevel 1) :=
    ((hD₁.mul hv.continuous).continuousOn.integrableOn_compact hC (μ := volume)).mono_set hO
  have iD₂ : IntegrableOn (fun q => D₂ q*v q) (aboveLevel 1) :=
    ((hD₂.mul hv.continuous).continuousOn.integrableOn_compact hC (μ := volume)).mono_set hO
  have mass : (∫ q in aboveLevel 1, D₁ q*v q) + (∫ q in aboveLevel 1,D₂ q*v q) =
      3*∫ q in aboveLevel 1,v q := by
    rw [← integral_add iD₁ iD₂,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    dsimp [D₁,D₂,topDeriv]
    ring
  have pc : Continuous (fun x : ℝ => P (x,1-x)*v (x,1-x)) :=
    (hP.mul hv.continuous).comp (continuous_id.prodMk hlower)
  have qc : Continuous (fun x : ℝ => Q (x,1-x)*v (x,1-x)) :=
    (hQ.mul hv.continuous).comp (continuous_id.prodMk hlower)
  have pc' : Continuous (fun y : ℝ => P (1-y,y)*v (1-y,y)) :=
    (hP.mul hv.continuous).comp (hlower.prodMk continuous_id)
  have hv₁ : Continuous (fun x : ℝ => v (x,1)) := hv.continuous.comp (continuous_id.prodMk continuous_const)
  have hv₂ : Continuous (fun y : ℝ => v (1,y)) := hv.continuous.comp (continuous_const.prodMk continuous_id)
  have hpface (y : ℝ) : P (1,y) = 1 := by
    have hP' : outerProfile (1-l.1) = 0 := by
      have hhh : (1:ℝ)/3 < 1-l.1 := by unfold sumValue at hl; linarith
      simp only [outerProfile,ite_eq_right (not_lt.mpr (show -(1:ℝ)/3 ≤ 1-l.1 by linarith)),
        ite_eq_right (not_le.mpr hhh)]
    norm_num [P,topEntry,hP']
  have hqface (x : ℝ) : Q (x,1) = 1 := by
    have hP' : outerProfile (1-l.2) = 0 := by
      have hhh : (1:ℝ)/3 < 1-l.2 := by unfold sumValue at hl; linarith
      simp only [outerProfile,ite_eq_right (not_lt.mpr (show -(1:ℝ)/3 ≤ 1-l.2 by linarith)),
        ite_eq_right (not_le.mpr hhh)]
    norm_num [Q,topEntry,hP']
  simp only [hpface,one_mul] at hor
  simp only [hqface,one_mul] at ver
  rw [intervalIntegral.integral_sub (hv₁.intervalIntegrable ..) (qc.intervalIntegrable ..)] at ver
  rw [intervalIntegral.integral_sub (hv₂.intervalIntegrable ..) (pc'.intervalIntegrable ..)] at hor
  have flip := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => P (x,1-x)*v (x,1-x)) (a := (0:ℝ)) (b := 1) 1
  simp only [sub_sub_cancel,sub_self,sub_zero] at flip
  rw [flip] at hor
  have line : (∫ x in (0:ℝ)..1,lowTopLine l x*v (x,1-x)) =
      (∫ x in (0:ℝ)..1,P (x,1-x)*v (x,1-x)) + ∫ x in (0:ℝ)..1,Q (x,1-x)*v (x,1-x) := by
    change (∫ x in (0:ℝ)..1, (P (x,1-x)+Q (x,1-x))*v (x,1-x)) = _
    simp_rw [add_mul]
    exact intervalIntegral.integral_add (pc.intervalIntegrable ..) (qc.intervalIntegrable ..)
  rw [eqn,integral_add iP iQ,hor,ver,line]
  linarith only [mass]

theorem low_top_winner_integral (weight : ℝ → ℝ) {l : ℝ × ℝ}
    (hl₁ : 0 ≤ l.1) (hl₂ : 0 ≤ l.2) (hl : sumValue l ≤ 1/3)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    (∫ q in aboveLevel 1,(fderiv ℝ v q) (field weight q l)) =
      (∫ x in (0:ℝ)..1,v (x,1))+(∫ y in (0:ℝ)..1,v (1,y))-
      (∫ x in (0:ℝ)..1,lowTopLine l x*v (x,1-x))-3*∫ q in aboveLevel 1,v q :=
  (low_top_winner_balance weight hl₁ hl₂ hl hv).2

end
end ShiftedAuction.Boundary
