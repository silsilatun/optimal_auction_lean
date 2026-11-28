module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Subdivision of a tensor product of Bernstein polynomials. All subdivision
coefficients are integers. Rational arithmetic is needed only for the final scale. -/
namespace ShiftedAuction.BernsteinTensor
@[expose] public section
open Finset Set
noncomputable section

def weighted {n : ℕ} (a f : Fin n → ℝ) := ∑ i, a i * f i
def basis (d : ℕ) (x : ℝ) (i : Fin (d+1)) : ℝ :=
  d.choose i.val * x^i.val * (1-x)^(d-i.val)

private theorem weight_nonneg {n} {a f : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ weighted a f := sum_nonneg (fun i _ => mul_nonneg (ha i) (hf i))

private theorem basis_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 1) (d) (i : Fin (d+1)) :
    0 ≤ basis d x i := by
  have h₁ := hx.1
  have h₂ := sub_nonneg.mpr hx.2
  unfold basis; positivity

private theorem weighted_comm {m n} (a : Fin m → ℝ) (b : Fin n → ℝ) (f : Fin m → Fin n → ℝ) :
    weighted a (fun i => weighted b (f i)) = weighted b (fun j => weighted a (fun i => f i j)) := by
  unfold weighted
  simp_rw [Finset.mul_sum,mul_left_comm (a _) (b _)]
  rw [Finset.sum_comm]

private theorem weighted_scale {n} (a f : Fin n → ℝ) (v : ℝ) :
    weighted a (fun i => v*f i) = v*weighted a f := by
  unfold weighted; rw [Finset.mul_sum]; exact sum_congr rfl (fun i _ => mul_left_comm ..)

def interpolate {K : Type*} [Ring K] (n x : K) (f : ℕ → K) (k : ℕ) :=
  (n-x)*f k + x*f (k+1)

/-- Blossom of the Bernstein basis at the lower and upper end of a subinterval.
The denominator n^d is kept outside. -/
def blossom (n j : ℤ) (ones i : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun k => if k = i then 1 else 0
  | d+1 => interpolate n (if d < ones then j+1 else j) (blossom n j ones i d)

def subWeight (d n j : ℕ) (k i : Fin (d+1)) : ℤ := blossom n j k.val i.val d 0

private theorem subdivide2 (j : Fin 4) (n : ℕ) (hn : n = 2 ∨ n = 4) (u : ℝ) (f : Fin 3 → ℝ) :
    weighted (basis 2 u) (fun k => weighted (fun i => (subWeight 2 n j k i : ℝ)) f) =
      (n:ℝ)^2 * weighted (basis 2 ((j.val+u)/n)) f := by
  rcases hn with rfl|rfl <;> fin_cases j <;>
    norm_num [weighted,basis,Fin.sum_univ_succ,subWeight,blossom,interpolate,Nat.choose] <;> ring

private theorem subdivide4 (j : Fin 4) (u : ℝ) (f : Fin 5 → ℝ) :
    weighted (basis 4 u) (fun k => weighted (fun i => (subWeight 4 4 j k i : ℝ)) f) =
      (4:ℝ)^4 * weighted (basis 4 ((j.val+u)/4)) f := by
  fin_cases j <;>
    norm_num [weighted,basis,Fin.sum_univ_succ,subWeight,blossom,interpolate,Nat.choose] <;> ring

abbrev Net := Fin 3 → Fin 3 → Fin 5 → ℤ

def evaluate (c : Net) (t a b : ℝ) : ℝ :=
  weighted (basis 2 t) (fun i => weighted (basis 2 a) (fun j => weighted (basis 4 b)
    (fun k => (c i j k : ℝ))))

def control (c : Net) (p : Fin 2) (q r : Fin 4) (x y : Fin 3) (z : Fin 5) : ℤ :=
  ∑ i, subWeight 2 2 p x i * ∑ j, subWeight 2 4 q y j * ∑ k, subWeight 4 4 r z k * c i j k

private theorem second_subdivision (q : Fin 4) (a : ℝ) (w : Fin 3 → ℝ) (f : Fin 3 → Fin 3 → ℝ) :
    weighted (basis 2 a) (fun y => weighted w (fun i =>
      weighted (fun j => (subWeight 2 4 q y j : ℝ)) (f i))) =
      4^2*weighted w (fun i => weighted (basis 2 ((q.val+a)/4)) (f i)) := by
  rw [weighted_comm]
  simp_rw [subdivide2 q 4 (Or.inr rfl),weighted_scale]
  norm_num

private theorem third_subdivision (r : Fin 4) (b : ℝ) (w v : Fin 3 → ℝ) (f : Fin 3 → Fin 3 → Fin 5 → ℝ) :
    weighted (basis 4 b) (fun z => weighted w (fun i => weighted v (fun j =>
      weighted (fun k => (subWeight 4 4 r z k : ℝ)) (f i j)))) =
      4^4*weighted w (fun i => weighted v (fun j => weighted (basis 4 ((r.val+b)/4)) (f i j))) := by
  rw [weighted_comm]
  simp_rw [weighted_comm (basis 4 b) v,subdivide4,weighted_scale]

theorem evaluate_on_box {c : Net} (p : Fin 2) (q r : Fin 4) {t a b : ℝ}
    (ht : t ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hc : ∀ x y z, 0 ≤ control c p q r x y z) :
    0 ≤ evaluate c ((p.val+t)/2) ((q.val+a)/4) ((r.val+b)/4) := by
  let f := fun x y z => ((control c p q r x y z : ℤ) : ℝ)
  have nn : 0 ≤ weighted (basis 2 t) (fun x => weighted (basis 2 a) (fun y =>
      weighted (basis 4 b) (fun z => f x y z))) :=
    weight_nonneg (basis_nonneg ht _) (fun x => weight_nonneg (basis_nonneg ha _) (fun y =>
      weight_nonneg (basis_nonneg hb _) (fun z => by dsimp [f]; exact_mod_cast hc x y z)))
  have expand (x y z) : f x y z = weighted (fun i => (subWeight 2 2 p x i : ℝ)) (fun i =>
      weighted (fun j => (subWeight 2 4 q y j : ℝ)) (fun j =>
        weighted (fun k => (subWeight 4 4 r z k : ℝ)) (fun k => (c i j k : ℝ)))) := by
    unfold f control weighted; push_cast; rfl
  simp_rw [expand,third_subdivision,weighted_scale,second_subdivision,weighted_scale] at nn
  have hp : ∃ j : Fin 4, j.val = p.val := ⟨⟨p.val,by omega⟩,rfl⟩
  obtain ⟨j,hj⟩ := hp
  simp_rw [← hj,subdivide2 j 2 (Or.inl rfl)] at nn
  dsimp only [evaluate]
  rw [hj] at nn
  norm_num at nn
  linarith

end
end
end ShiftedAuction.BernsteinTensor
