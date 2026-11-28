module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

namespace ShiftedAuction.BoxArithmetic

@[expose] public section
open Set

inductive Expr where
  | scalar (q : ℚ)
  | first | second | third
  | add (a b : Expr) | neg (a : Expr) | mul (a b : Expr) | pow (a : Expr) (n : ℕ)
deriving Inhabited

instance (n : ℕ) : OfNat Expr n := ⟨.scalar n⟩
instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨fun a b => .add a (.neg b)⟩
instance : Neg Expr := ⟨.neg⟩
instance : Mul Expr := ⟨.mul⟩
instance : Pow Expr ℕ := ⟨.pow⟩

noncomputable def Expr.real (x y z : ℝ) : Expr → ℝ
  | .scalar q => (q : ℝ)
  | .first => x
  | .second => y
  | .third => z
  | .add a b => a.real x y z + b.real x y z
  | .neg a => -a.real x y z
  | .mul a b => a.real x y z * b.real x y z
  | .pow a n => (a.real x y z)^n

@[simp] theorem real_add (a b : Expr) (x y z : ℝ) :
    (a+b).real x y z = a.real x y z + b.real x y z := rfl
@[simp] theorem real_sub (a b : Expr) (x y z : ℝ) :
    (a-b).real x y z = a.real x y z - b.real x y z := by
  change a.real x y z + -(b.real x y z) = _
  exact (sub_eq_add_neg _ _).symm
@[simp] theorem real_mul (a b : Expr) (x y z : ℝ) :
    (a*b).real x y z = a.real x y z * b.real x y z := rfl
@[simp] theorem real_pow (a : Expr) (n : ℕ) (x y z : ℝ) :
    (a^n).real x y z = (a.real x y z)^n := rfl
@[simp] theorem real_nat (n : ℕ) (x y z : ℝ) :
    (OfNat.ofNat n : Expr).real x y z = (n:ℝ) := by
  change ((n : ℚ) : ℝ) = _
  norm_cast
@[simp] theorem real_scalar (q : ℚ) (x y z : ℝ) : (Expr.scalar q).real x y z = (q:ℝ) := rfl

theorem Expr.continuous_real {X : Type} [TopologicalSpace X] (e : Expr) {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t => e.real (x t) (y t) (z t)) := by
  induction e <;> simp only [Expr.real] <;> fun_prop

end
end ShiftedAuction.BoxArithmetic
