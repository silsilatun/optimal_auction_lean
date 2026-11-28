import ShiftedAuction.CornerIntegration
import ShiftedAuction.Threshold

/-! The losing measure below the reserve and the boundary trace forced by its flux. -/
noncomputable section
namespace ShiftedAuction
open MeasureTheory Set Boundary

def noSaleAction (c e : ℝ) (φ : ℝ × ℝ → ℝ) :=
  φ (0,0) - 3 * (∫ q in levelCell 0 e (fun _ => 0) id, φ q) -
    c * (∫ t in (0:ℝ)..e, φ (t,0) + φ (0,t))

private theorem triangle_area_integral {e : ℝ} (he : 0 ≤ e) :
    (∫ _q in levelCell 0 e (fun _ => 0) id, (1:ℝ)) = e^2/2 := by
  have H := integral_triangle_levels (p:=(0:ℝ)) (s:=e) (g:=fun _ => (1:ℝ))
    (φ:=fun _ => (1:ℝ)) le_rfl he continuousOn_const continuous_const
  simpa [levelAverage, integral_id] using H

theorem noSale_total_mass (c : ℝ) : noSaleAction c (reserve c) (fun _ => 1) = 0 := by
  unfold noSaleAction
  rw [triangle_area_integral (reserve_pos c).le]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith only [reserve_quadratic c]

theorem noSale_loser_nonpos {c : ℝ} (hc : 0 ≤ c) {φ : ℝ × ℝ → ℝ}
    (hφ : Continuous φ) (hm : Monotone φ) : noSaleAction c (reserve c) φ ≤ 0 := by
  let e := reserve c
  have he : 0 ≤ e := (reserve_pos c).le
  have hm' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : φ (0,0) ≤ φ (x,y) := hm ⟨hx,hy⟩
  have H := integral_triangle_levels (p:=(0:ℝ)) (s:=e) (g:=fun _ => (1:ℝ)) (φ:=φ)
    le_rfl he continuousOn_const hφ
  simp only [one_mul, mul_one] at H
  have hav {t : ℝ} (ht : 0 ≤ t) : φ (0,0) ≤ levelAverage φ t := by
    have hn (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : φ (0,0) ≤ φ (u*t,(1-u)*t) :=
      hm' (mul_nonneg hu.1 ht) (mul_nonneg (sub_nonneg.mpr hu.2) ht)
    have hmono := intervalIntegral.integral_mono_on (μ:=volume) (zero_le_one : (0:ℝ) ≤ 1)
      (intervalIntegrable_const) ((hφ.comp (by fun_prop :
        Continuous (fun u : ℝ => (u*t,(1-u)*t)))).intervalIntegrable ..) hn
    simpa [levelAverage] using hmono
  have harea := intervalIntegral.integral_mono_on he
    ((continuous_id.mul continuous_const).intervalIntegrable (μ:=volume) 0 e)
    ((continuous_id.mul (continuous_levelAverage hφ)).intervalIntegrable ..)
    (fun t (ht : t ∈ Icc 0 e) => mul_le_mul_of_nonneg_left (hav ht.1) ht.1)
  have harea' : e^2/2 * φ (0,0) ≤ ∫ t in (0:ℝ)..e, t*levelAverage φ t := by
    change (∫ t in (0:ℝ)..e, t*φ (0,0)) ≤ _ at harea
    simpa [intervalIntegral.integral_mul_const, integral_id] using harea
  have hedge : e*(φ (0,0)+φ (0,0)) ≤ ∫ t in (0:ℝ)..e, φ (t,0)+φ (0,t) := by
    have H' := intervalIntegral.integral_mono_on (μ:=volume) he intervalIntegrable_const
      (((hφ.comp (by fun_prop : Continuous (fun t : ℝ => (t,(0:ℝ))))).add
      (hφ.comp (by fun_prop : Continuous (fun t : ℝ => ((0:ℝ),t))))).intervalIntegrable ..)
      (fun t (ht : t ∈ Icc 0 e) => add_le_add (hm' ht.1 le_rfl) (hm' le_rfl ht.1))
    simpa [mul_add] using H'
  have hmass : (1-3*(e^2/2)-2*c*e)*φ (0,0) = 0 := by
    have : 1-3*(e^2/2)-2*c*e = 0 := by linarith only [reserve_quadratic c]
    rw [this, zero_mul]
  change φ (0,0) - 3*_ - c*_ ≤ 0
  rw [H]
  nlinarith only [harea',mul_le_mul_of_nonneg_left hedge hc,hmass]

/-- On the reserve side the sum has its smallest possible integral. Hence each
component of the trace attains its lower bound almost everywhere on that side. -/
theorem reserve_trace_forced {c e : ℝ} (he : 0 ≤ e) {A B : ℝ → ℝ}
    (hA : IntervalIntegrable A volume 0 e) (hB : IntervalIntegrable B volume 0 e)
    (hfloor : ∀ᵐ t ∂volume.restrict (Ioc 0 e), -c ≤ A t ∧ -c ≤ B t)
    (hflux : (∫ t in (0:ℝ)..e, A t+B t) = -2*c*e) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 e), A t = -c ∧ B t = -c := by
  let f := fun t => A t+B t+2*c
  have hf : IntervalIntegrable f volume 0 e := (hA.add hB).add intervalIntegrable_const
  have hzero : (∫ t in Ioc 0 e, f t) = 0 := by
    rw [← intervalIntegral.integral_of_le he]
    change (∫ t in (0:ℝ)..e, (A t+B t)+2*c) = 0
    rw [intervalIntegral.integral_add (show IntervalIntegrable (fun t => A t+B t) volume 0 e from hA.add hB)
      intervalIntegrable_const, hflux, intervalIntegral.integral_const]
    simp [smul_eq_mul]
    <;> ring
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 e)] f := by
    filter_upwards [hfloor] with t ht; dsimp [f]; linarith [ht.1,ht.2]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hf.1).mp hzero
  filter_upwards [hfloor,hz] with t ht hz
  change A t+B t+2*c=0 at hz
  constructor <;> linarith [ht.1,ht.2]

end ShiftedAuction
