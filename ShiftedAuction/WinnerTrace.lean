import ShiftedAuction.WinnerBands
import ShiftedAuction.WinnerTie
import ShiftedAuction.OuterEdges

noncomputable section
namespace ShiftedAuction.Menu
open Set Boundary OuterField MeasureTheory

theorem winner_trace_physical (z : Bid) (w : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (s : ℝ)
    (hd : ∀ x : ℝ, DifferentiableAt ℝ (fun q => stream w q (bidPoint z)) (x,s-x)) :
    winnerTrace z w v s =
      ∫ x in winnerLower z s..winnerUpper z s,
        ((field w (x,s-x) (bidPoint z)).1+(field w (x,s-x) (bidPoint z)).2)*v (x,s-x) := by
  let a := winnerLower z s
  let d := winnerUpper z s-a
  let P := fun t : ℝ => (a+d*t,s-(a+d*t))
  let F := fun x : ℝ => ((field w (x,s-x) (bidPoint z)).1+(field w (x,s-x) (bidPoint z)).2)*v (x,s-x)
  have point (u : ℝ) :
      (d*(3*s/2-1)+deriv (fun t => stream w (P t) (bidPoint z)) u)*v (P u) =
      d*F (a+d*u) := by
    let q := P u
    let D := fderiv ℝ (fun t => stream w t (bidPoint z)) q
    have hD : HasFDerivAt (fun t => stream w t (bidPoint z)) D q := (hd _).hasFDerivAt
    have hx : HasDerivAt (fun t => stream w (t,q.2) (bidPoint z)) (D (1,0)) q.1 :=
      hD.comp_hasDerivAt_of_eq _ ((hasDerivAt_id q.1).prodMk (hasDerivAt_const _ q.2)) rfl
    have hy : HasDerivAt (fun t => stream w (q.1,t) (bidPoint z)) (D (0,1)) q.2 :=
      hD.comp_hasDerivAt_of_eq _ ((hasDerivAt_const _ q.1).prodMk (hasDerivAt_id q.2)) rfl
    have hX : HasDerivAt (fun t : ℝ => a+d*t) d u := by
      simpa using (((hasDerivAt_id u).const_mul d).const_add a)
    have hP : HasDerivAt P (d,-d) u := hX.prodMk (hX.const_sub s)
    have hT : HasDerivAt (fun t => stream w (P t) (bidPoint z)) (D (d,-d)) u :=
      hD.comp_hasDerivAt_of_eq _ hP rfl
    have de : D (d,-d)=d*(D (1,0)-D (0,1)) := by
      rw [show ((d,-d):ℝ × ℝ)=d • (((1,0):ℝ × ℝ)-(0,1)) by ext <;> simp,map_smul,map_sub,smul_eq_mul]
    change (_+_)*v q = d*(((field w q (bidPoint z)).1+(field w q (bidPoint z)).2)*v q)
    simp only [field,hx.deriv,hy.deriv,hT.deriv,de]
    have hs : q.1+q.2=s := by simp [q,P]
    linear_combination (d*3/2*v q)*hs
  change (∫ u in (0:ℝ)..1,(d*(3*s/2-1)+deriv (fun t => stream w (P t) (bidPoint z)) u)*v (P u)) =
    ∫ x in a..winnerUpper z s,F x
  calc
    _ = ∫ u in (0:ℝ)..1,d*F (a+d*u) := intervalIntegral.integral_congr (fun u _ => point u)
    _ = _ := ?_
  rw [intervalIntegral.integral_const_mul]
  have H := intervalIntegral.smul_integral_comp_add_mul F (a := (0:ℝ)) (b := 1) d a
  simpa [smul_eq_mul,d] using H

theorem diagonal_trace (z : Bid) (w : ℝ → ℝ) (v : ℝ × ℝ → ℝ)
    (hs : 0 < total z) (ht : total z < 2) (h₁ : total z ≠ 1)
    (h₅ : total z ≠ 1/5) (hw : DifferentiableAt ℝ w (total z)) :
    winnerTrace z w v (total z) =
    ∫ x in tieStart z.1 z.2..tieEnd z.1 z.2,
      tieFlux w (total z) x z.1 * v (x,total z-x) := by
  have he : total z-(z.1:ℝ) = (z.2:ℝ) := by simp [total]
  have b := face_intervals z.1.property z.2.property
  have bl : winnerLower z (total z)=tieStart z.1 z.2 := b.2.2.2.2.2.1.symm
  have br : winnerUpper z (total z)=tieEnd z.1 z.2 := b.2.2.2.2.2.2.symm
  rw [winner_trace_physical,bl,br]
  · simp only [tieFlux,he,bidPoint]
  · intro x
    have h : sumValue (x,total z-x)=total z := by simp [sumValue]
    apply stream_regular <;> rw [h] <;> assumption

end ShiftedAuction.Menu
