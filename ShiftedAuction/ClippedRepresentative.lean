module
public import ShiftedAuction.CornerStreamRegular
public import ShiftedAuction.MiddleEdges
import Mathlib.Tactic

/-! Regular continuations of the two winner formulas needed when a split
rectangle is present. Only the top denominator needs a cutoff. -/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open Set OuterField

private theorem reg_const (k : ℝ) : LocallyC11 (fun _ : ℝ × ℝ => k) :=
  LocallyC11.of_contDiff contDiff_const

private theorem reg_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : LocallyC11 f :=
  LocallyC11.of_contDiff hf

theorem strip_representative (w : ℝ → ℝ) (l : ℝ × ℝ) (hr : 1/3 ≤ rho l) :
    ∃ A, LocallyC11 A ∧ ∀ q : ℝ × ℝ, sumValue q ∈ Icc (1/3:ℝ) 1 → stream w q l = A q := by
  let T := fun u : ℝ => 1-outerPrimitive u*(11/384)⁻¹
  let α := fun s p x : ℝ => (1-s+p)*outerProfile (p-x)-outerProfile (s-x)*T (s-p)
      +(1-s)*outerProfile x*T p
  have sR : LocallyC11 sumValue := reg_smooth (by unfold sumValue; fun_prop)
  have hT : LocallyC11 T := (LocallyC11.of_contDiff contDiff_const).sub
    (locallyC11_primitive.mul (LocallyC11.of_contDiff contDiff_const))
  have reg (P : ℝ × ℝ → ℝ) (hp : LocallyC11 P) (x : ℝ) :
      LocallyC11 (fun q => α (sumValue q) (P q) x) :=
    (((((reg_const 1).sub sR).add hp).mul (locallyC11_profile.comp (hp.sub (reg_const x)))).sub
      ((locallyC11_profile.comp (sR.sub (reg_const x))).mul (hT.comp (sR.sub hp)))).add
        ((((reg_const 1).sub sR).mul (reg_const (outerProfile x))).mul (hT.comp hp))
  refine ⟨fun q => α (sumValue q) q.1 l.1-α (sumValue q) q.2 l.2,
    (reg Prod.fst (reg_smooth (by fun_prop)) _).sub (reg Prod.snd (reg_smooth (by fun_prop)) _),?_⟩
  intro q hq
  simp only [stream,ite_eq_right hr.not_gt,alpha,ite_eq_right (show ¬sumValue q ≤ 1/5 by linarith [hq.1]),
    ite_eq_left hq.2,strip,tail,primitive_plateau hq.1,α,T]
  simp only [div_eq_mul_inv]

theorem top_representative (w : ℝ → ℝ) (l : ℝ × ℝ) {d : ℝ} (hd : d < 2) :
    ∃ A, LocallyC11 A ∧ ∀ q : ℝ × ℝ, sumValue q ∈ Icc 1 d → stream w q l = A q := by
  let e := 2-d
  have he : 0 < e := sub_pos.mpr hd
  let I := fun t : ℝ => (outerPrimitive (positiveLevel e t))⁻¹
  have hI : LocallyC11 I := LocallyC11.inv_scalar (locallyC11_primitive.comp
    (LocallyC11.of_contDiff (contDiff_positiveLevel e))) (fun x => (primitive_pos (positiveLevel_pos he x)).ne')
  let α := fun s p x : ℝ => (1-s+p)*outerProfile (p-x)-
    (2-s)*outerProfile (1-x)*(1-outerPrimitive (1-p)*I (2-s))
  have sR : LocallyC11 sumValue := reg_smooth (by unfold sumValue; fun_prop)
  have reg (P : ℝ × ℝ → ℝ) (hp : LocallyC11 P) (x : ℝ) : LocallyC11 (fun q => α (sumValue q) (P q) x) := by
    apply LocallyC11.sub
    · exact ((((reg_const 1).sub sR).add hp).mul (locallyC11_profile.comp (hp.sub (reg_const x))))
    · exact (((reg_const 2).sub sR).mul (reg_const (outerProfile (1-x)))).mul
        ((reg_const 1).sub ((locallyC11_primitive.comp ((reg_const 1).sub hp)).mul
          (hI.comp ((reg_const 2).sub sR))))
  let B := fun q : ℝ × ℝ => α (sumValue q) q.1 l.1-α (sumValue q) q.2 l.2
  have hB : LocallyC11 B :=
    (reg Prod.fst (reg_smooth (by fun_prop)) _).sub (reg Prod.snd (reg_smooth (by fun_prop)) _)
  have agree {q : ℝ × ℝ} (hq : sumValue q ≤ d) (p x : ℝ) :
      top (sumValue q) p x = α (sumValue q) p x := by
    simp only [top,tail,α,I,positiveLevel_eq he (show e ≤ 2-sumValue q by dsimp [e]; linarith),div_eq_mul_inv]
  by_cases h : rho l < 1/3
  · refine ⟨fun q => B q+correctionWeight (rho l)*correction q l,
      hB.add (reg_smooth ?_),?_⟩
    · unfold correction; simp only [div_eq_mul_inv]; fun_prop
    · intro q hq; simp only [stream,ite_eq_left h,agree hq.2,B]
  · refine ⟨B,hB,?_⟩
    intro q hq
    have hz : ¬sumValue q ≤ 1/5 := by linarith [hq.1]
    have hA (p x : ℝ) : alpha w (sumValue q) p x=α (sumValue q) p x := by
      rw [alpha,ite_eq_right hz,← agree hq.2]
      by_cases hs : sumValue q ≤ 1
      · rw [ite_eq_left hs,le_antisymm hs hq.1,strip_top_match]
      · rw [ite_eq_right hs]
    rw [stream,ite_eq_right h]
    exact congrArg₂ (·-·) (hA q.1 l.1) (hA q.2 l.2)

end
end
end ShiftedAuction.Boundary
