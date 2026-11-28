module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! Arithmetic circuits with integer coefficients in three variables.
The monomial expansion only occurs in the proof of the coefficient bound. -/
namespace ShiftedAuction.BoxArithmetic
@[expose] public section
open Finset

structure Exponents where
  x : ℕ
  y : ℕ
  z : ℕ
deriving Inhabited, DecidableEq

def Exponents.plus (a b : Exponents) : Exponents := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def Exponents.join (a b : Exponents) : Exponents := ⟨max a.x b.x,max a.y b.y,max a.z b.z⟩
def Exponents.bounded (a b : Exponents) : Prop := a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z
instance (a b : Exponents) : Decidable (a.bounded b) :=
  inferInstanceAs (Decidable (a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z))

inductive ZExpr where
  | lit (c : ℤ) | X | Y | Z
  | add (a b : ZExpr) | neg (a : ZExpr) | mul (a b : ZExpr)
deriving Inhabited

def ZExpr.evaluate {R : Type} [Ring R] (x y z : R) : ZExpr → R
  | .lit c => (c : R)
  | .X => x
  | .Y => y
  | .Z => z
  | .add a b => a.evaluate x y z+b.evaluate x y z
  | .neg a => -a.evaluate x y z
  | .mul a b => a.evaluate x y z*b.evaluate x y z

def ZExpr.grade : ZExpr → Exponents
  | .lit _ => ⟨0,0,0⟩
  | .X => ⟨1,0,0⟩
  | .Y => ⟨0,1,0⟩
  | .Z => ⟨0,0,1⟩
  | .add a b => a.grade.join b.grade
  | .neg a => a.grade
  | .mul a b => a.grade.plus b.grade

def ZExpr.height : ZExpr → ℕ
  | .lit c => c.natAbs
  | .X | .Y | .Z => 1
  | .add a b => a.height+b.height
  | .neg a => a.height
  | .mul a b => a.height*b.height

structure Monomial where
  powers : Exponents
  coefficient : ℤ

def Monomial.times (a b : Monomial) : Monomial :=
  ⟨a.powers.plus b.powers,a.coefficient*b.coefficient⟩
def Monomial.opposite (a : Monomial) : Monomial := ⟨a.powers,-a.coefficient⟩
def Monomial.value {R : Type} [CommRing R] (x y z : R) (a : Monomial) :=
  (a.coefficient : R)*x^a.powers.x*y^a.powers.y*z^a.powers.z

def ZExpr.terms : ZExpr → List Monomial
  | .lit c => [⟨⟨0,0,0⟩,c⟩]
  | .X => [⟨⟨1,0,0⟩,1⟩]
  | .Y => [⟨⟨0,1,0⟩,1⟩]
  | .Z => [⟨⟨0,0,1⟩,1⟩]
  | .add a b => a.terms++b.terms
  | .neg a => a.terms.map Monomial.opposite
  | .mul a b => a.terms.flatMap (fun t => b.terms.map (t.times ·))

theorem value_times {R : Type} [CommRing R] (x y z : R) (a b : Monomial) :
    (a.times b).value x y z = a.value x y z*b.value x y z := by
  simp [Monomial.value,Monomial.times,Exponents.plus,pow_add]
  ring

private theorem sum_image_mul {R A : Type} [CommRing R] (f : A → R) (v : R) (l : List A) :
    (l.map (fun a => v * f a)).sum = v*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,mul_add]

private theorem sum_image_neg {R A : Type} [CommRing R] (f : A → R) (l : List A) :
    (l.map (fun a => -(f a))).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,add_comm]

theorem evaluate_terms {R} [CommRing R] (e : ZExpr) (x y z : R) :
    (e.terms.map (Monomial.value x y z)).sum = e.evaluate x y z := by
  induction e with
  | lit c | X | Y | Z => simp [ZExpr.terms,ZExpr.evaluate,Monomial.value]
  | add a b ha hb => simp [ZExpr.terms,ZExpr.evaluate,ha,hb]
  | neg a ha =>
    simp only [ZExpr.terms,List.map_map,ZExpr.evaluate,← ha]
    rw [← sum_image_neg]
    congr 2
    funext v
    simp [Monomial.value,Monomial.opposite]
  | mul a b ha hb =>
    rw [ZExpr.terms,ZExpr.evaluate,← ha,← hb]
    induction a.terms with
    | nil => simp
    | cons v l ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,
        List.map_cons,List.sum_cons,ih,add_mul]
      congr 1
      rw [← sum_image_mul]
      congr 2
      funext u
      exact value_times x y z v u

def mass (ts : List Monomial) := (ts.map (fun t => t.coefficient.natAbs)).sum

theorem mass_terms (e : ZExpr) : mass e.terms = e.height := by
  induction e with
  | lit c | X | Y | Z => simp [ZExpr.terms,ZExpr.height,mass]
  | neg a ha => simpa [ZExpr.terms,ZExpr.height,mass,List.map_map,Function.comp_def,Monomial.opposite] using ha
  | add a b ha hb => simp only [ZExpr.terms,ZExpr.height,mass,List.map_append,List.sum_append,← ha,← hb]
  | mul a b ha hb =>
    rw [ZExpr.terms,ZExpr.height,← ha,← hb]
    induction a.terms with
    | nil => simp [mass]
    | cons v l ih =>
      simp only [List.flatMap_cons,mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        add_mul,List.map_map,Function.comp_def,Monomial.times,Int.natAbs_mul] at *
      rw [ih]
      congr 1
      induction b.terms with
      | nil => simp
      | cons u l ih' => simp [ih',mul_add]

theorem bound_term (e : ZExpr) (v : Monomial) (hv : v ∈ e.terms) : v.powers.bounded e.grade := by
  induction e generalizing v with
  | lit c | X | Y | Z =>
    simp only [ZExpr.terms,List.mem_singleton] at hv
    subst v
    simp [ZExpr.grade,Exponents.bounded]
  | neg a ih =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    exact ih t ht
  | add a b ha hb =>
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨hx,hy,hz⟩ := ha v h
      exact ⟨hx.trans (le_max_left ..),hy.trans (le_max_left ..),hz.trans (le_max_left ..)⟩
    · obtain ⟨hx,hy,hz⟩ := hb v h
      exact ⟨hx.trans (le_max_right ..),hy.trans (le_max_right ..),hz.trans (le_max_right ..)⟩
  | mul a b ha hb =>
    obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨hx,hy,hz⟩ := ha t ht
    obtain ⟨hx',hy',hz'⟩ := hb u hu
    exact ⟨Nat.add_le_add hx hx',Nat.add_le_add hy hy',Nat.add_le_add hz hz'⟩

end
end ShiftedAuction.BoxArithmetic
