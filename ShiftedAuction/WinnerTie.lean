module
public import ShiftedAuction.StreamRegularity
public import ShiftedAuction.MiddleFloor
public import ShiftedAuction.BlockRowField

/-! Exchange of the two bidders on the diagonal. The polynomial
correction in the upper block has the same sum of normal components
after the winner and loser are interchanged. -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section

private def upperTieBase (s p q : ℝ) := 3*p/2-1/2 + outerProfile (p-q) +
  (1-p)*outerKappa ((s-p)-(s-q)) -
  outerProfile (1-q)*topTailDerivative (2-s) (1-p) +
  outerProfile (1-(s-q))*(topTailDerivative (2-s) (1-(s-p))-
    (2-s)*outerProfile (1-(s-p))/outerPrimitive (2-s))

private def upperTieExtra (s p q : ℝ) :=
  let r := 2-s
  let u := (1-p)/r
  if r<1/3 then correctionWeight r*r*correctionG u (1-u) ((1-q)/r) else 0

private theorem first_upper_on_tie (w : ℝ → ℝ) {s : ℝ} (hs : 1<s) (hs' : s<2)
    (p q : ℝ) : (field w (p,s-p) (q,s-q)).1=upperTieBase s p q+upperTieExtra s p q := by
  have hS : sumValue (p,s-p)=s := by simp [sumValue]
  have hR : rho (q,s-q)=2-s := by simp [rho,sumValue]
  have he (t : ℝ) : (1-(s-t))/(2-s)=1-(1-t)/(2-s) := by field_simp [(sub_pos.mpr hs').ne']; ring
  by_cases hb : 2-s<1/3
  · rw [Rows.field_block_first w (by rwa [hS]) (by rw [hR]; linarith) (by rwa [hR]),
      upperTieBase,upperTieExtra,hR,hS,ite_eq_left hb,he p]
  · rw [top_field_first w (by rwa [hS]) (by rwa [hS]) (by rw [hR]; linarith),
      upperTieBase,upperTieExtra,hS,ite_eq_right hb,add_zero]

private theorem upper_base_exchange (s p q : ℝ) :
    upperTieBase s p q + upperTieBase s (s-p) (s-q) =
    upperTieBase s q p + upperTieBase s (s-q) (s-p) := by
  have hK : outerKappa (q-p)=outerKappa (p-q) := by rw [show q-p= -(p-q) by ring,slope_even]
  simp only [upperTieBase,sub_sub_cancel,show s-p-(s-q)=q-p by ring,
    show s-q-(s-p)=p-q by ring,hK]
  ring

private theorem upper_extra_exchange {s : ℝ} (hs : s<2) (p q : ℝ) :
    upperTieExtra s p q + upperTieExtra s (s-p) (s-q) =
    upperTieExtra s q p + upperTieExtra s (s-q) (s-p) := by
  have he (t : ℝ) : (1-(s-t))/(2-s)=1-(1-t)/(2-s) := by field_simp [(sub_pos.mpr hs).ne']; ring
  have G (u b : ℝ) : correctionG u (1-u) b+correctionG (1-u) u (1-b) =
      correctionG b (1-b) u+correctionG (1-b) b (1-u) := by unfold correctionG topQ topY; ring
  by_cases h : 2-s<1/3
  · simp only [upperTieExtra,ite_eq_left h,he,sub_sub_cancel,← mul_add]
    rw [G]
  · simp only [upperTieExtra,ite_eq_right h]

def tieFlux (w : ℝ → ℝ) (s p q : ℝ) :=
  (field w (p,s-p) (q,s-q)).1 + (field w (p,s-p) (q,s-q)).2

theorem upper_tie_exchange (w : ℝ → ℝ) {s : ℝ} (hs : 1<s) (hs' : s<2) (p q : ℝ) :
    tieFlux w s p q=tieFlux w s q p := by
  have H (a b : ℝ) : tieFlux w s a b =
      upperTieBase s a b + upperTieExtra s a b +
      (upperTieBase s (s-a) (s-b)+upperTieExtra s (s-a) (s-b)) := by
    have hR : rho (b,s-b)≠0 := by simp [rho,sumValue]; linarith
    rw [tieFlux,field_swap w _ _ hR,first_upper_on_tie w hs hs']
    have h₂ := first_upper_on_tie w hs hs' (s-a) (s-b)
    simpa only [sub_sub_cancel,Prod.swap] using congrArg
      (fun v => upperTieBase s a b + upperTieExtra s a b + v) h₂
  rw [H,H]
  linarith only [upper_base_exchange s p q,upper_extra_exchange hs' p q]

theorem regular_tie_exchange (w : ℝ → ℝ) {s : ℝ} (hs : 0<s) (hs' : s<2)
    (hK : s∉interiorKnots) (hone : s≠1) (hw : DifferentiableAt ℝ w s)
    (hpure : 1/5<s → w s=1) (p q : ℝ) : tieFlux w s p q=tieFlux w s q p := by
  rcases lt_or_gt_of_ne hone with h | h
  · have hcut : s≠1/5 := fun he => hK (by rw [he]; simp [interiorKnots])
    have H (a b : ℝ) : tieFlux w s a b = 3*s/2-1+((1-w s)*(1-1/s)+w s*stripTie s a b) := by
      have hS : sumValue (a,s-a)=s := by simp [sumValue]
      apply field_sum_from_tangent w _ (tangent_on_tie_for w hpure hs h.le a b)
      exact stream_regular (by rwa [hS]) (by rwa [hS]) (by rwa [hS]) (by rwa [hS]) (by rwa [hS])
    have hK' : outerKappa (q-p)=outerKappa (p-q) := by rw [show q-p= -(p-q) by ring,slope_even]
    rw [H,H]
    simp only [stripTie,hK']
    ring
  · exact upper_tie_exchange w h hs' p q

theorem reserve_tie_exchange {s : ℝ} (hs : 0<s) (hs' : s<2) (hK : s∉interiorKnots)
    (hone : s≠1) (p q : ℝ) : tieFlux outerWeight s p q=tieFlux outerWeight s q p :=
  regular_tie_exchange outerWeight hs hs' hK hone (weight_differentiable_off_knots hs hK) weight_pure p q

theorem must_sell_tie_exchange {s : ℝ} (hs : 0<s) (hs' : s<2) (hK : s∉interiorKnots)
    (hone : s≠1) (p q : ℝ) : tieFlux tableWeight s p q=tieFlux tableWeight s q p := by
  apply regular_tie_exchange tableWeight hs hs' hK hone (table_differentiable_regular hK) _ p q
  intro h
  unfold tableWeight
  split_ifs <;> linarith

end
end
end ShiftedAuction.OuterField
