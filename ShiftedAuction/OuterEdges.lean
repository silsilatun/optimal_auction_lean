import ShiftedAuction.PhysicalCells
import ShiftedAuction.SplitFlux

/-! The signed edge integrals at a fixed opponent. The two cross-item
rectangles exchange flux with the clipped winner and loser polygons. -/
noncomputable section
namespace ShiftedAuction.Menu
open MeasureTheory Set

def faceLower (a : ℝ) := max 0 (a-1/3)
def faceUpper (a : ℝ) := min 1 (a+1/3)
def tieEnd (a b : ℝ) := min (faceUpper a) (a+b)
def tieStart (a b : ℝ) := a+b-tieEnd b a

theorem face_intervals {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    faceLower a ∈ Icc 0 1 ∧ faceUpper a ∈ Icc 0 1 ∧
      0 ≤ tieStart a b ∧ tieStart a b ≤ tieEnd a b ∧ tieEnd a b ≤ 1 ∧
      tieStart a b = max (faceLower a) (a+b-1) ∧ tieEnd a b = min 1 (a+b-faceLower b) := by
  have hl : faceLower a ≤ a := max_le ha.1 (by linarith)
  have hu : a ≤ faceUpper a := le_min ha.2 (by linarith)
  have hstart : tieStart a b = max (faceLower a) (a+b-1) := by
    unfold tieStart tieEnd faceUpper faceLower
    rw [← max_sub_sub_left,← max_sub_sub_left]
    rw [show a+b-(b+1/3) = a-1/3 by ring,show a+b-(b+a)=0 by ring]
    ac_rfl
  have hend : tieEnd a b = min 1 (a+b-faceLower b) := by
    unfold tieEnd faceUpper faceLower
    rw [← min_sub_sub_left,sub_zero,show a+b-(b-1/3) = a+1/3 by ring]
    ac_rfl
  have hs : tieStart a b ≤ a := by rw [hstart]; exact max_le hl (by linarith [hb.2])
  have he : a ≤ tieEnd a b := le_min hu (by linarith [hb.1])
  exact ⟨⟨le_max_left ..,hl.trans ha.2⟩,⟨ha.1.trans hu,min_le_left ..⟩,
    hstart ▸ ((le_max_left 0 _).trans (le_max_left ..)),hs.trans he,
    (min_le_left _ _).trans (min_le_left _ _),hstart,hend⟩

def lineTest (v : ℝ × ℝ → ℝ) (x a b : ℝ) := ∫ t in a..b, v (x,t)

/-- Vertical sides of the loser, winner and both split rectangles, after
removing the common diagonal. A degenerate split rectangle contributes zero. -/
theorem vertical_edges_cancel {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {v : ℝ × ℝ → ℝ} (hv : Continuous v) :
    let u := faceLower a
    let U := faceUpper a
    let v₀ := faceLower b
    let V := faceUpper b
    let p := tieStart b a
    let q := tieEnd b a
    (lineTest v 1 p 1 - 3*u/2*lineTest v u q 1) +
      (3*U/2-1/2)*lineTest v U 0 p +
      (lineTest v 1 0 v₀-(3*U/2-1/2)*lineTest v U 0 v₀) +
      3*u/2*lineTest v u V 1 = lineTest v 1 0 1 := by
  dsimp only
  have adjacent (x p : ℝ) : lineTest v x 0 p + lineTest v x p 1 = lineTest v x 0 1 := by
    have hc : Continuous (fun t => v (x,t)) := hv.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)
  have hL : 3*faceLower a/2*lineTest v (faceLower a) (tieEnd b a) 1 =
      3*faceLower a/2*lineTest v (faceLower a) (faceUpper b) 1 := by
    rcases le_or_gt a (1/3) with h | h
    · rw [show faceLower a = 0 from max_eq_left (sub_nonpos.mpr h)]; simp
    · have he : faceUpper b ≤ b+a := (min_le_right _ _).trans (by linarith)
      rw [tieEnd,min_eq_left he]
  rw [hL]
  by_cases h : a+1/3 ≤ 1
  · have he : tieStart b a = faceLower b := by
      unfold tieStart tieEnd faceUpper faceLower
      rw [min_eq_right h]
      rcases le_or_gt 0 (b-1/3) with ht | ht
      · rw [max_eq_right ht,min_eq_left (by linarith)]; ring
      · rw [max_eq_left ht.le,min_eq_right (by linarith)]; ring
    rw [he]
    linarith only [adjacent 1 (faceLower b)]
  · have he : faceUpper a = 1 := min_eq_left (le_of_not_ge h)
    rw [he]
    linarith only [adjacent 1 (tieStart b a)]

/-- Reflection of a diagonal integral allows the two component jumps to
be tested against their sum, which is continuous through the tie. -/
theorem tie_flux_cancel {a b : ℝ} {F G : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ → ℝ}
    (ht : ∀ x ∈ uIcc (tieStart a b) (tieEnd a b),
      let q := (x,a+b-x)
      (F q).1+(F q).2 = (G q).1+(G q).2)
    (hF₁ : IntervalIntegrable (fun x => (F (x,a+b-x)).1*v (x,a+b-x)) volume (tieStart a b) (tieEnd a b))
    (hF₂ : IntervalIntegrable (fun x => (F (x,a+b-x)).2*v (x,a+b-x)) volume (tieStart a b) (tieEnd a b))
    (hG₁ : IntervalIntegrable (fun x => (G (x,a+b-x)).1*v (x,a+b-x)) volume (tieStart a b) (tieEnd a b))
    (hG₂ : IntervalIntegrable (fun x => (G (x,a+b-x)).2*v (x,a+b-x)) volume (tieStart a b) (tieEnd a b)) :
    (∫ y in tieStart b a..tieEnd b a, (F (a+b-y,y)).1*v (a+b-y,y))+
      (∫ x in tieStart a b..tieEnd a b,(F (x,a+b-x)).2*v (x,a+b-x)) =
    (∫ y in tieStart b a..tieEnd b a, (G (a+b-y,y)).1*v (a+b-y,y))+
      ∫ x in tieStart a b..tieEnd a b,(G (x,a+b-x)).2*v (x,a+b-x) := by
  have reflect (f : ℝ × ℝ → ℝ) :
      (∫ y in tieStart b a..tieEnd b a, f (a+b-y,y)) =
        ∫ x in tieStart a b..tieEnd a b, f (x,a+b-x) := by
    let g := fun x : ℝ => f (x,a+b-x)
    have he : (fun y => f (a+b-y,y)) = fun y => g (a+b-y) := by
      funext y; simp [g]
    rw [he,intervalIntegral.integral_comp_sub_left]
    simp only [tieStart,add_comm b a,sub_sub_cancel]
    rfl
  rw [reflect (fun q => (F q).1*v q),reflect (fun q => (G q).1*v q),
    ← intervalIntegral.integral_add hF₁ hF₂,← intervalIntegral.integral_add hG₁ hG₂]
  apply intervalIntegral.integral_congr
  intro x hx
  exact (by simpa only [add_mul] using congrArg (fun t : ℝ => t*v (x,a+b-x)) (ht x hx))

end ShiftedAuction.Menu
