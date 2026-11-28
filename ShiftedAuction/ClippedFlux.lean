module
public import ShiftedAuction.CornerStreamGreen
public import ShiftedAuction.CornerStreamRegular
import Mathlib.Tactic

/-! Green's identity in winner coordinates on a band clipped by two
affine lines. The sides include the faces at which a split sale begins. -/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open MeasureTheory Set

structure AffineBand where
  leftAtZero : ℝ
  leftSlope : ℝ
  rightAtZero : ℝ
  rightSlope : ℝ

namespace AffineBand
def left (b : AffineBand) (s : ℝ) := b.leftAtZero+b.leftSlope*s
def right (b : AffineBand) (s : ℝ) := b.rightAtZero+b.rightSlope*s
def width (b : AffineBand) (s : ℝ) := b.right s-b.left s
def speed (b : AffineBand) (u : ℝ) := b.leftSlope+(b.rightSlope-b.leftSlope)*u
def xCoord (b : AffineBand) (s u : ℝ) := b.left s+b.width s*u
def point (b : AffineBand) (q : ℝ × ℝ) := cellPoint b.left b.right q.1 q.2
def levelFlux (b : AffineBand) (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  b.width q.1*(3*q.1/2-1)+partialY A q
def lateralFlux (b : AffineBand) (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  3*b.xCoord q.1 q.2/2-1/2-b.speed q.2*(3*q.1/2-1)-partialX A q

theorem deriv_left (b : AffineBand) (s : ℝ) : HasDerivAt b.left b.leftSlope s := by
  convert (((hasDerivAt_id s).const_mul b.leftSlope).const_add b.leftAtZero) using 1
  · rfl
  · ring

theorem deriv_right (b : AffineBand) (s : ℝ) : HasDerivAt b.right b.rightSlope s := by
  convert (((hasDerivAt_id s).const_mul b.rightSlope).const_add b.rightAtZero) using 1
  · rfl
  · ring

theorem speed_eq (b : AffineBand) (s u : ℝ) : cellSpeed b.left b.right s u = b.speed u := by
  rw [cellSpeed,(b.deriv_left s).deriv,(b.deriv_right s).deriv]; rfl

theorem smooth (b : AffineBand) : ContDiff ℝ 2 b.point := by
  unfold point cellPoint left right; fun_prop

theorem chart_green (b : AffineBand) {a d : ℝ} (had : a ≤ d) {A v : ℝ × ℝ → ℝ}
    (hA : LocallyC11 A) (hv : LocallyLipschitz v) :
    let R := Ioc a d ×ˢ Ioc (0:ℝ) 1
    (∫ q in R, b.levelFlux A q*coordDerivX v q+b.lateralFlux A q*coordDerivY v q) =
      (∫ u in (0:ℝ)..1,b.levelFlux A (d,u)*v (d,u)-b.levelFlux A (a,u)*v (a,u)) +
      (∫ s in a..d,b.lateralFlux A (s,1)*v (s,1)-b.lateralFlux A (s,0)*v (s,0)) -
      ∫ q in R,3*b.width q.1*v q := by
  have evalLip (e : ℝ × ℝ) : LocallyLipschitz (fun q => fderiv ℝ A q e) :=
    (show ContDiff ℝ 1 (fun T : ((ℝ × ℝ) →L[ℝ] ℝ) => T e) by fun_prop).locallyLipschitz.comp hA.gradient
  have P : LocallyLipschitz (b.levelFlux A) :=
    (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1+q.2) by fun_prop).locallyLipschitz.comp
      ((show ContDiff ℝ 1 (fun q : ℝ × ℝ => b.width q.1*(3*q.1/2-1)) by
         unfold width left right; fun_prop).locallyLipschitz.prodMk (evalLip (0,1)))
  have Q : LocallyLipschitz (b.lateralFlux A) :=
    (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1-q.2) by fun_prop).locallyLipschitz.comp
      ((show ContDiff ℝ 1 (fun q : ℝ × ℝ => 3*b.xCoord q.1 q.2/2-1/2-b.speed q.2*(3*q.1/2-1)) by
         unfold xCoord speed width left right; fun_prop).locallyLipschitz.prodMk (evalLip (1,0)))
  apply rectangle_flux_ae had zero_le_one hv P Q
  filter_upwards [stream_mixed_ae (hA.contDiff.differentiable (by decide)) hA.gradient a d 0 1] with q h
  obtain ⟨m,hm₁,hm₂⟩ := h
  have dS := ((((hasDerivAt_id q.1).const_mul 3).div_const 2).sub_const 1)
  have dW := (b.deriv_right q.1).sub (b.deriv_left q.1)
  have du := (((hasDerivAt_id q.2).const_mul (b.width q.1)).const_add (b.left q.1))
  have ds := (((hasDerivAt_id q.2).const_mul (b.rightSlope-b.leftSlope)).const_add b.leftSlope)
  have dP := ((dW.mul dS).add hm₁).deriv
  have dQ := (((((du.const_mul 3).div_const 2).sub_const (1/2)).sub
    (ds.mul_const (3*q.1/2-1))).sub hm₂).deriv
  change deriv (fun s => b.levelFlux A (s,q.2)) q.1 = _ at dP
  change deriv (fun u => b.lateralFlux A (q.1,u)) q.2 = _ at dQ
  change deriv (fun s => b.levelFlux A (s,q.2)) q.1+deriv (fun u => b.lateralFlux A (q.1,u)) q.2 = _
  rw [dP,dQ]
  simp only [Pi.sub_apply,id_eq,width]
  ring

end AffineBand
end
end
end ShiftedAuction.Boundary
