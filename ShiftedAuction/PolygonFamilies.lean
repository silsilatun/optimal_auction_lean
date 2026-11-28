import ShiftedAuction.TopPolygonRows
import ShiftedAuction.UpperPolygonRows
import ShiftedAuction.MiddlePolygonRows
import ShiftedAuction.LowPolygonRows
import ShiftedAuction.RegularLevels
import Mathlib.Tactic

/-! One-dimensional signs for both item coordinates on each regular
fixed-winner polygon, with either choice of the low-level mixing weight. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField

private theorem all_field_swap (w : ℝ → ℝ) (h l : ℝ × ℝ) :
    (field w h.swap l.swap).1 = (field w h l).2 := by
  by_cases hr : rho l ≠ 0
  · exact field_swap_fst w h l hr
  have hz : rho l = 0 := not_ne_iff.mp hr
  have hzs : rho l.swap = 0 := by rw [show rho l.swap=rho l by dsimp [rho,sumValue]; ring,hz]
  have he : (fun y : ℝ => stream w (h.2,y) l.swap) = -(fun y => stream w (y,h.2) l) := by
    funext y
    change stream w (h.2,y) l.swap = -stream w (y,h.2) l
    simp [stream,correction,hz,hzs,show (0:ℝ)<1/3 by norm_num,sumValue,add_comm h.2 y]
    <;> ring
  change 3*h.2/2-1/2-deriv (fun y => stream w (h.2,y) l.swap) h.1 =
    3*h.2/2-1/2+deriv (fun y => stream w (y,h.2) l) h.1
  rw [he,deriv.neg,sub_neg_eq_add]

theorem physical_field_transpose (w : ℝ → ℝ) (h : ℝ × ℝ) :
    transposedField (field w h) = field w h.swap := by
  funext q
  apply Prod.ext
  · exact (all_field_swap w h q.swap).symm
  · exact all_field_swap w h.swap q

theorem physical_density_transpose (w : ℝ → ℝ) (h : ℝ × ℝ) :
    transposedDensity (physicalColDensity w h) = physicalRowDensity w h.swap := by
  funext q
  have hr : rho q.swap = rho q := by dsimp [rho,sumValue]; ring
  have h₁ : (fun x => (field w h (q.2,x)).2) = (fun x => (field w h.swap (x,q.2)).1) :=
    funext (fun x => (all_field_swap w h (q.2,x)).symm)
  have h₂ : (fun x => (field w h (x,q.1)).1) = (fun x => (field w h.swap (q.1,x)).2) :=
    funext (fun x => all_field_swap w h.swap (q.1,x))
  simp only [transposedDensity,physicalColDensity,physicalRowDensity,physicalBlockDeficit,hr,Prod.fst_swap,
    Prod.snd_swap,h₁,h₂]
  split_ifs <;> ring

theorem physicalLoser_eq_rows (w : ℝ → ℝ) (h : ℝ × ℝ) :
    physicalLoser w h = rowColumnAction (physicalRows w h) (physicalRows w h.swap) := by
  simp only [physicalLoser,losingAction,physical_field_transpose,physical_density_transpose,physicalRows]

def FiberFamily.SignedAt (R : FiberFamily) (t : ℝ) :=
  0 ≤ R.stop t ∧ 0 ≤ R.edge t ∧ 0 ≤ R.mass t ∧
    IntervalIntegrable (R.density t) volume 0 (R.stop t) ∧
    0 ≤ᵐ[volume.restrict (Ioc 0 (R.stop t))] R.density t

theorem signed_regular_rows (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h) ∧
      LowSigns (sumValue h) (activeWeight w (sumValue h)) dw) :
    ∀ t ∈ Icc 0 (physicalRows w h).top, (physicalRows w h).SignedAt t := by
  intro t ht
  let s := sumValue h
  have hp : h.1 ∈ Icc 0 s := ⟨h₁.1,by dsimp [s,sumValue]; linarith [h₂.1]⟩
  have he : (h.1,s-h.1) = h := by
    rcases h with ⟨x,y⟩
    change (x,x+y-x) = (x,y)
    congr 1; ring
  rcases lt_or_ge s (1/3) with hlo | hlo
  · obtain ⟨dw,hD,hL⟩ := hw hlo
    have ht' : t ∈ Icc 0 s := ⟨ht.1,ht.2.trans (min_le_right ..)⟩
    have H := low_physical_row w hs hlo hp ht' hD hL
    rwa [he] at H
  rcases lt_or_gt_of_ne hK with hmid | hhigh
  · have ht' : t ∈ Icc 0 (physicalRows w (h.1,s-h.1)).top := by simpa only [he] using ht
    have H := middle_physical_row w hlo hmid hp ht'
    rwa [he] at H
  rcases le_or_gt s (5/3) with hu | hu
  · exact upper_physical_row w h₁ h₂ hhigh hu ht
  · exact top_physical_row w h₁.2 h₂.2 hu.le hS
      ⟨ht.1,ht.2.trans ((min_le_left ..).trans (min_le_left ..))⟩

theorem must_sell_signed_rows {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1) (hKn : sumValue h ∉ interiorKnots) :
    ∀ t ∈ Icc 0 (physicalRows tableWeight h).top, (physicalRows tableWeight h).SignedAt t :=
  signed_regular_rows _ h₁ h₂ hs hS hK (fun hlo => must_sell_low_signs hs hlo hKn)

theorem finite_outer_signed_rows {h : ℝ × ℝ}
    (h₁ : h.1 ∈ Icc (0:ℝ) 1) (h₂ : h.2 ∈ Icc (0:ℝ) 1)
    (hZ : interfaceLevel ≤ sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hKn : sumValue h ∉ interiorKnots) :
    ∀ t ∈ Icc 0 (physicalRows outerWeight h).top, (physicalRows outerWeight h).SignedAt t :=
  signed_regular_rows _ h₁ h₂ (by linarith [interfaceLevel_bounds.1]) hS hK
    (fun hlo => finite_low_signs hZ hlo hKn)

end
end ShiftedAuction.Rows
