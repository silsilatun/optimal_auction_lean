module
public import ShiftedAuction.BlockEdgeGrid
import Mathlib.Tactic

namespace ShiftedAuction.Rows.EdgePolynomial
@[expose] public section
noncomputable section
open Polynomial

private def certPoly (b c : ℝ) : ℝ[X] := 6*(C (h0 b c)+X*(C (h1 b c)+X*(C (h2 b c)+X*(C (h3 b c)+X*(C (h4 b c)+X*(C (h5 b c)+X*(C (h6 b c)+X*(C (h7 b c)+X*(C (h8 b c)+X*(C (h9 b c)+X*(C (h10 b c)+X*(C (h11 b c)+X*(C (h12 b c)+X*(C (h13 b c)+X*(C (h14 b c)+X*(C (h15 b c)+X*(C (h16 b c))))))))))))))))))

private theorem eval_source (t b c : ℝ) :
    eval t (expanded X (C b) (C c)) = expanded t b c := by
  simp [expanded,homogeneous,profileH,primitiveH,slopeH]

private theorem eval_cert (t b c : ℝ) : eval t (certPoly b c) = positiveForm t b c := by
  simp [certPoly,positiveForm]
  exact Or.inl (mul_comm _ _)

theorem checkBySections (b c : ℝ)
    (sections : ∀ i : Fin 18, expanded (i.val:ℝ) b c = positiveForm i.val b c) (a : ℝ) :
    expanded a b c = positiveForm a b c := by
  have hp : (expanded X (C b) (C c)).natDegree ≤ 17 := by
    dsimp only [expanded,homogeneous,primitiveH,profileH,slopeH]
    compute_degree! <;> norm_num
  have hq : (certPoly b c).natDegree ≤ 17 := by unfold certPoly; compute_degree <;> norm_num
  have hh : expanded X (C b) (C c) = certPoly b c := by
    apply eq_of_natDegree_lt_card_of_eval_eq (f:=fun i : Fin 18 => (i.val:ℝ))
    · intro i j hij
      change (i.val:ℝ) = (j.val:ℝ) at hij
      exact Fin.ext (by exact_mod_cast hij)
    · intro i
      simpa only [eval_source,eval_cert] using sections i
    · rw [Fintype.card_fin]
      omega
  rw [← eval_source, hh, eval_cert]

theorem homogeneous_scale (d a b c t : ℝ) :
    homogeneous (d*a) (d*b) (d*c) (d*t) = d^17*homogeneous a b c t := by
  have hp (x : ℝ) : profileH (d*x) (d*t) = d^5*profileH x t := by unfold profileH; ring
  have hj (x : ℝ) : primitiveH (d*x) (d*t) = d^5*primitiveH x t := by unfold primitiveH; ring
  have hk (x : ℝ) : slopeH (d*x) (d*t) = d^4*slopeH x t := by unfold slopeH; ring
  simp only [homogeneous,show d*b-d*a=d*(b-a) by ring,show d*c-d*b+d*a=d*(c-b+a) by ring,
    show -(d*a)=d*(-a) by ring,hp,hj,hk]
  ring

theorem homogeneous_nonneg_of_grid (grid : ∀ a b c : ℝ, expanded a b c = positiveForm a b c)
    {a b c t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hct : c ≤ t) :
    0 ≤ homogeneous a b c t := by
  have H (z : ℝ) (hz : c < z) : 0 ≤ homogeneous a b c z := by
    let d := z-c
    let x := a/d
    let y := (b-a)/d
    let w := (c-b)/d
    have hd : 0 < d := sub_pos.mpr hz
    have h := positiveForm_nonneg (a:=x) (b:=y) (c:=w) (div_nonneg ha hd.le)
      (div_nonneg (sub_nonneg.mpr hab) hd.le) (div_nonneg (sub_nonneg.mpr hbc) hd.le)
    rw [← grid] at h
    unfold expanded at h
    have hh := mul_nonneg (pow_nonneg hd.le 17) h
    rw [← homogeneous_scale] at hh
    have h₁ : d*x = a := by dsimp only [x]; field_simp [hd.ne']
    have h₂ : d*y = b-a := by dsimp only [y]; field_simp [hd.ne']
    have h₃ : d*w = c-b := by dsimp only [w]; field_simp [hd.ne']
    rwa [h₁,show d*(x+y)=b by linarith only [h₁,h₂],
      show d*(x+y+w)=c by linarith only [h₁,h₂,h₃],
      show d*(x+y+w+1)=z by dsimp [d] at *; linarith only [h₁,h₂,h₃]] at hh
  have hc : Continuous (homogeneous a b c) := by unfold homogeneous profileH primitiveH slopeH; fun_prop
  have hcl : closure (Set.Ioi c) ⊆ {z : ℝ | 0 ≤ homogeneous a b c z} :=
    closure_minimal (fun z hz => H z hz) (isClosed_le continuous_const hc)
  rw [closure_Ioi] at hcl
  exact hcl hct

end
end
end ShiftedAuction.Rows.EdgePolynomial
