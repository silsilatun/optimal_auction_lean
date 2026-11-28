import ShiftedAuction.MiddleFloor
import ShiftedAuction.Rows

/-! Integrating a middle-strip row across the point where the second
derivative of the profile jumps. Its total deficit is the face or tie slack. -/
namespace ShiftedAuction.OuterField
noncomputable section
open Set MeasureTheory

def middleRowDensity (s p x : ℝ) := 3/2+middleMixed s p x

theorem middle_density_integrable (s p a b : ℝ) :
    IntervalIntegrable (middleRowDensity s p) volume a b := by
  let G := fun x : ℝ => 3/2+outerKappa (p-x)-
    outerKappa (s-x)*outerProfile (s-p)/outerPrimitive s-outerKappa x*tail s p
  let V := fun x : ℝ => bandSecond (s-x)*tail s (s-p)
  let U := {x : ℝ | s-x ≤ 1/3}
  have hK := slope_continuous
  have hG : Continuous G := by dsimp [G]; fun_prop (disch := assumption)
  have hV : Continuous V := by dsimp [V,bandSecond]; fun_prop
  have hU : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  have he : middleRowDensity s p = fun x => G x+U.indicator V x := by
    funext x
    by_cases hx : s-x ≤ 1/3 <;>
      simp [middleRowDensity,middleMixed,G,V,U,Set.indicator,profileSecond,hx] <;> ring
  rw [he]
  apply (hG.intervalIntegrable (μ:=volume) a b).add
  exact intervalIntegrable_iff.mpr ((hV.intervalIntegrable (μ:=volume) a b).def'.indicator hU)

theorem middle_row_mass (w : ℝ → ℝ) {s p y e : ℝ} (hs : 1/3≤s) (hs' : s<1)
    (hy : 0≤y) (he : 0≤e) (he' : e+y≤s) :
    Rows.rowMass e ((field w (p,s-p) (0,y)).1) 0 (middleRowDensity s p) =
    3*e/2-(field w (p,s-p) (e,y)).1 := by
  let F := fun x => 3*x/2+stripLevelDerivative s p x
  have hP : Continuous outerProfile := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_outerProfile x).continuousAt)
  have hK := slope_continuous
  have hF : Continuous F := by dsimp [F,stripLevelDerivative]; fun_prop (disch := assumption)
  let c := min e (s-1/3)
  have hc₀ : 0≤c := le_min he (sub_nonneg.mpr hs)
  have hc₁ : c≤e := min_le_left .. 
  have hc₂ : c≤s-1/3 := min_le_right ..
  have part (a b : ℝ) (hab : a≤b) (hbs : b≤s) (hc : ∀ x ∈ Ioo a b, s-x≠1/3) :
      (∫ x in a..b, middleRowDensity s p x)=F b-F a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF.continuousOn _ (middle_density_integrable ..)
    intro x hx
    have h := (((hasDerivAt_id x).const_mul (3:ℝ)).div_const 2).add
      (derivative_row (p:=p) (hx.2.le.trans hbs) (hc x hx))
    convert h using 1
    · rfl
    · unfold middleRowDensity
      ring
  have hL := part 0 c hc₀ (by linarith) (fun x hx => by linarith [hx.2])
  have hR := part c e hc₁ (by linarith) (fun x hx => by
    rcases le_total e (s-1/3) with h | h
    · have hce : c=e := min_eq_left h
      linarith [hx.1,hx.2]
    · have hce : c=s-1/3 := min_eq_right h
      linarith [hx.1])
  have hI := intervalIntegral.integral_add_adjacent_intervals
    (middle_density_integrable s p 0 c) (middle_density_integrable s p c e)
  rw [hL,hR] at hI
  have hS : sumValue (p,s-p)=s := by simp [sumValue]
  have hρ (v : ℝ) (hv : v≤e) : 1/3≤rho (v,y) := by dsimp [rho,sumValue]; linarith
  rw [Rows.rowMass,← hI,
    middle_field_first w (by rwa [hS]) (by rwa [hS]) (hρ 0 he),
    middle_field_first w (by rwa [hS]) (by rwa [hS]) (hρ e le_rfl),hS]
  dsimp [F]
  ring

theorem middle_row_mass_nonneg (w : ℝ → ℝ) {s p y : ℝ} (hs : 1/3≤s) (hs' : s<1)
    (hp : p ∈ Icc 0 s) (hy : y ∈ Icc 0 s) (hY : y≤s-p+1/3) :
    0 ≤ Rows.rowMass (Rows.rowEnd p s y) ((field w (p,s-p) (0,y)).1) 0 (middleRowDensity s p) := by
  let e := Rows.rowEnd p s y
  have he : 0≤e := le_min (le_min zero_le_one (by linarith [hp.1])) (sub_nonneg.mpr hy.2)
  have he' : e≤s-y := min_le_right ..
  rw [middle_row_mass w hs hs' hy.1 he (by linarith)]
  have hright : s-y≤1 := by linarith [hy.1]
  rcases le_total (p+1/3) (s-y) with h | h
  · have hb : e = p+1/3 := by
      dsimp [e,Rows.rowEnd]
      rw [min_eq_right (h.trans hright),min_eq_left h]
    rw [hb,middle_face_value w hs hs' hp hy.1 (by linarith)]
    linarith
  · have hb : e = s-y := min_eq_right (le_min hright h)
    have H := middle_tie_component_le w hs hs' hp (show s-y∈Icc 0 s from ⟨by linarith [hy.2],by linarith [hy.1]⟩)
      (by rw [abs_le]; constructor <;> linarith)
    rw [sub_sub_cancel] at H
    rw [hb]
    exact sub_nonneg.mpr H

theorem middle_tested_row (w : ℝ → ℝ) {s p y : ℝ} (hs : 1/3≤s) (hs' : s<1)
    (hp : p ∈ Icc 0 s) (hy : y ∈ Icc 0 s) (hY : y≤s-p+1/3) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (uIcc 0 (Rows.rowEnd p s y)))
    (hmono : MonotoneOn g (Icc 0 (Rows.rowEnd p s y))) (hg₀ : 0≤g 0) :
    Rows.testedRow (Rows.rowEnd p s y) ((field w (p,s-p) (0,y)).1) 0 (middleRowDensity s p) g ≤ 0 := by
  let e := Rows.rowEnd p s y
  have he : 0≤e := le_min (le_min zero_le_one (by linarith [hp.1])) (sub_nonneg.mpr hy.2)
  have he' : e≤s-y := min_le_right ..
  apply Rows.testedRow_nonpos he (middle_density_integrable ..) _ hcont hmono hg₀ le_rfl
    (middle_row_mass_nonneg w hs hs' hp hy hY)
  intro x hx
  unfold middleRowDensity
  linarith only [middle_row_deficit hs hp.1 hp.2 (by linarith [hx.2,hy.1] : x≤s)]

end
end ShiftedAuction.OuterField
