import ShiftedAuction.ExitDecomposition
import ShiftedAuction.PolygonTieIntegrals
import ShiftedAuction.WinnerTrace

noncomputable section
namespace ShiftedAuction.Rows
open MeasureTheory Set Menu OuterField

def loserVertical (v : ℝ × ℝ → ℝ) (a b : ℝ) :=
  (3*faceUpper a/2-1/2)*lineTest v (faceUpper a) 0 (tieStart b a)

theorem exit_with_diagonal (z : Bid) (w : ℝ → ℝ) (hs : 0 < total z) (ht : total z < 2)
    (h₁ : total z ≠ 1) (h₅ : total z ≠ 1/5) (hw : DifferentiableAt ℝ w (total z))
    (hA : total z < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (total z))
    (he : ∀ x y : ℝ,tieFlux w (total z) x y=tieFlux w (total z) y x)
    {v : ℝ × ℝ → ℝ} (hv : Continuous v) :
    polygonExit (bidPoint z) (field w (bidPoint z)) v =
      v (0,0)+loserVertical v z.1 z.2+loserVertical (fun q => v q.swap) z.2 z.1+
      winnerTrace z w v (total z) := by
  let a : ℝ := z.1
  let b : ℝ := z.2
  let S := field w (a,b)
  let V := fun q : ℝ × ℝ => v q.swap
  have hab : b+a=a+b := add_comm .. 
  have hT := physical_tie_integrals w z.1.property z.2.property hs ht h₁ hA hv
  have E := exit_row_parts z.1.property z.2.property S hv (fun t hy hU hsum =>
    winner_first_face w z.1.property.1 hy hU.le z.2.property.2 hsum h₁) hT.2.1
  have eface (t : ℝ) (hy : 0≤t) (hU : b+1/3<1) (h : b+1/3+t≤b+a) :
      (transposedField S (b+1/3,t)).1=3*b/2 := by
    change (field w (a,b) (t,b+1/3)).2=_
    rw [field_swap w _ _ (show rho (t,b+1/3)≠0 by
      change (2-(t+(b+1/3)))≠0; change a+b<2 at ht; linarith)]
    exact winner_first_face w z.2.property.1 hy hU.le z.1.property.2 h (hab ▸ h₁)
  have i : IntervalIntegrable (fun x => (transposedField S (b+a-x,x)).1*V (b+a-x,x))
      volume (tieStart a b) (tieEnd a b) := by
    simpa only [transposedField,V,Prod.fst_swap,Prod.swap_prod_mk,hab,S,a,b] using hT.1.2
  have ES := exit_row_parts z.2.property z.1.property (transposedField S) (hv.comp continuous_swap) eface i
  let F (x : ℝ) := (S (x,a+b-x)).1*v (x,a+b-x)
  let G (x : ℝ) := (S (x,a+b-x)).2*v (x,a+b-x)
  have reflected : (∫ y in tieStart b a..tieEnd b a,(S (a+b-y,y)).1*v (a+b-y,y)) =
      ∫ x in tieStart a b..tieEnd a b,F x := by
    have e : (fun y => (S (a+b-y,y)).1*v (a+b-y,y)) = fun y => F (a+b-y) := by
      funext y; simp [F]
    rw [e,intervalIntegral.integral_comp_sub_left]
    simp only [tieStart,hab,sub_sub_cancel]
  have eD : winnerTrace z w v (total z) =
      (∫ x in tieStart a b..tieEnd a b,F x) + ∫ x in tieStart a b..tieEnd a b,G x := by
    rw [diagonal_trace z w v hs ht h₁ h₅ hw,← intervalIntegral.integral_add hT.1.1 hT.1.2]
    apply intervalIntegral.integral_congr
    intro x _
    change tieFlux w (total z) x a*v (x,total z-x)=F x+G x
    rw [he x a]
    have h : total z-a=b := by simp [total,a,b]
    simp only [tieFlux,h,F,G,S,a,b,total,add_mul,add_sub_cancel_left]
  change v (0,0)+exitRow (a,b) S v+exitRow (b,a) (transposedField S) V = _
  change exitRow (a,b) S v=loserVertical v a b+_ at E
  change exitRow (b,a) (transposedField S) V=loserVertical V b a+_ at ES
  rw [E,ES,reflected,eD]
  simp only [V,G,transposedField,Prod.fst_swap,Prod.swap_prod_mk,Function.comp_apply,hab,a,b]
  ring

end ShiftedAuction.Rows
