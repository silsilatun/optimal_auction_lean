import ShiftedAuction.OuterEdges
import ShiftedAuction.PolygonExit
import ShiftedAuction.WinnerBoundary

noncomputable section
namespace ShiftedAuction.Rows
open Set MeasureTheory Menu OuterField

theorem exit_row_parts {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (S : ℝ × ℝ → ℝ × ℝ) {v : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hface : ∀ t, 0 ≤ t → a+1/3 < 1 → a+1/3+t ≤ a+b →
      (S (a+1/3,t)).1 = 3*a/2)
    (htie : IntervalIntegrable (fun t => (S (a+b-t,t)).1*v (a+b-t,t)) volume
      (tieStart b a) (tieEnd b a)) :
    exitRow (a,b) S v =
      (3*faceUpper a/2-1/2)*lineTest v (faceUpper a) 0 (tieStart b a) +
      ∫ t in tieStart b a..tieEnd b a,(S (a+b-t,t)).1*v (a+b-t,t) := by
  let U := faceUpper a
  let p := tieStart b a
  let q := tieEnd b a
  let E (t : ℝ) := ((S (rowEnd a (a+b) t,t)).1-edgeCharge a (a+b) t (fun x => (S (x,t)).1))*
    v (rowEnd a (a+b) t,t)
  have hp : 0 ≤ p := (face_intervals hb ha).2.2.1
  have hq : p ≤ q := (face_intervals hb ha).2.2.2.1
  have he : p = max 0 (a+b-U) := by
    dsimp [p,tieStart,tieEnd,U]
    rw [← max_sub_sub_left,show b+a-(a+b)=0 by ring,max_comm,add_comm b a]
  have h₁ : E =ᵐ[volume.restrict (uIoc 0 p)] fun t => (3*U/2-1/2)*v (U,t) := by
    rw [uIoc_of_le hp]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=0) (b:=p))] with t h
    have hs : U ≤ a+b-t := by
      have hh := h.2
      rw [he,max_def] at hh
      split at hh <;> linarith [h.1]
    have hr : rowEnd a (a+b) t = U := min_eq_left hs
    by_cases hU : 1 ≤ a+1/3
    · have hu : U = 1 := min_eq_left hU
      have hS := exit_coefficient_square (S := fun x => (S (x,t)).1) hU (hu ▸ hs)
      change (_-_)*_ = _
      rw [hS,hr,hu]; ring
    · have hu : U = a+1/3 := min_eq_right (lt_of_not_ge hU).le
      have hS := exit_coefficient_interior (S := fun x => (S (x,t)).1) (s := a+b) (t := t)
        (fun hh => hU hh.1)
      dsimp [E]; rw [hS,hr,hu,hface t h.1.le (lt_of_not_ge hU) (by linarith)]
      ring
  have h₂ : E =ᵐ[volume.restrict (uIoc p q)] fun t => (S (a+b-t,t)).1*v (a+b-t,t) := by
    rw [uIoc_of_le hq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=p) (b:=q))] with t h
    have ht := (le_max_right 0 (a+b-U)).trans_lt (he ▸ h.1 : max 0 (a+b-U) < t)
    have hs : a+b-t < U := by linarith
    have hi : a+b-t < 1 := hs.trans_le (min_le_left ..)
    dsimp [E]
    rw [exit_coefficient_interior (h:=a) (s:=a+b) (t:=t) (S:=fun x => (S (x,t)).1)
        (fun hh => (not_le.mpr hi) hh.2),
      show rowEnd a (a+b) t = a+b-t from min_eq_right hs.le]
  have hi : IntervalIntegrable (fun t => (3*U/2-1/2)*v (U,t)) volume 0 p :=
    (continuous_const.mul (hv.comp (continuous_const.prodMk continuous_id))).intervalIntegrable .. 
  change (∫ t in (0:ℝ)..min (min 1 (b+1/3)) (a+b),E t) = _
  rw [add_comm a b]
  change (∫ t in (0:ℝ)..q,E t) = _ 
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.congr_ae h₁.symm) (htie.congr_ae h₂.symm),
    intervalIntegral.integral_congr_ae_restrict h₁,intervalIntegral.integral_congr_ae_restrict h₂,
    intervalIntegral.integral_const_mul]
  simp only [lineTest,U,p,q,add_comm b a]

end ShiftedAuction.Rows
