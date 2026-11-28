module
public import ShiftedAuction.IntegerPolynomial

/-! Recover the signs of the coefficients by evaluating an integer circuit at
three powers of one base. The base exceeds twice the sum of absolute monomial
coefficients, so a negative coefficient must create a large remainder. -/
namespace ShiftedAuction.BoxArithmetic
@[expose] public section
open Finset

def Exponents.key (p : Exponents) := p.x+32*p.y+256*p.z
def coefficient (ts : List Monomial) (i : ℕ) : ℤ :=
  (ts.map (fun t => if i = t.powers.key then t.coefficient else 0)).sum

theorem coefficient_bound (ts : List Monomial) (i : ℕ) : (coefficient ts i).natAbs ≤ mass ts := by
  induction ts with
  | nil => simp [coefficient,mass]
  | cons a l ih =>
    simp only [coefficient,mass,List.map_cons,List.sum_cons] at *
    refine (Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ ih)
    split <;> simp

def standardValue {R : Type} [CommRing R] (x y z : R) (i : ℕ) := x^(i%32)*y^(i/32%8)*z^(i/256)

private theorem decode (t : Exponents) (hd : t.bounded ⟨31,7,6⟩) :
    t.key < 1792 ∧ t.key%32=t.x ∧ t.key/32%8=t.y ∧ t.key/256=t.z := by
  obtain ⟨hx,hy,hz⟩ := hd
  dsimp at hx hy hz
  unfold Exponents.key
  omega

theorem evaluate_grouped {R} [CommRing R] (x y z : R) (ts : List Monomial)
    (hd : ∀ t ∈ ts, t.powers.bounded ⟨31,7,6⟩) :
    ∑ i ∈ range 1792, ((coefficient ts i : ℤ) : R)*standardValue x y z i =
      (ts.map (Monomial.value x y z)).sum := by
  induction ts with
  | nil => simp [coefficient]
  | cons a l ih =>
    have hD := decode a.powers (hd a (by simp))
    have hL := ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    have hG (i : ℕ) : coefficient (a::l) i = (if i=a.powers.key then a.coefficient else 0)+coefficient l i := rfl
    simp_rw [hG,Int.cast_add,add_mul]
    rw [sum_add_distrib,hL]
    simp only [List.map_cons,List.sum_cons]
    apply congrArg (· + (List.map (Monomial.value x y z) l).sum)
    simp_rw [apply_ite (fun n : ℤ => (n : R)),Int.cast_zero,ite_mul,zero_mul]
    simp [hD.1,standardValue,Monomial.value,hD.2.1,hD.2.2.1,hD.2.2.2,mul_assoc]

theorem expression_grouped {R} [CommRing R] (x y z : R) (e : ZExpr)
    (hd : e.grade.bounded ⟨31,7,6⟩) :
    ∑ i ∈ range 1792, ((coefficient e.terms i : ℤ) : R)*standardValue x y z i = e.evaluate x y z := by
  rw [← evaluate_terms]
  apply evaluate_grouped
  intro t ht
  obtain ⟨hx,hy,hz⟩ := bound_term e t ht
  exact ⟨hx.trans hd.1,hy.trans hd.2.1,hz.trans hd.2.2⟩

def radix (base : ℤ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f 0 + base*radix base (fun i => f (i+1)) n

theorem radix_eq_sum (B : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    radix B f n = ∑ i ∈ range n, f i*B^i := by
  induction n generalizing f with
  | zero => simp [radix]
  | succ n ih =>
    rw [radix,ih,sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

def digitsSmall (H : ℕ) (base : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n+1, m => decide (m % base ≤ (H:ℤ)) && digitsSmall H base n (m/base)

private theorem nonneg_digits (H : ℕ) (B : ℤ) (hB : 2*(H:ℤ)<B)
    (f : ℕ → ℤ) (n : ℕ) (hH : ∀ i < n, (f i).natAbs ≤ H)
    (hchk : digitsSmall H B n (radix B f n) = true) : ∀ i < n, 0 ≤ f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let tail := radix B (fun i => f (i+1)) n
    change decide ((f 0+B*tail)%B ≤ (H:ℤ)) && digitsSmall H B n ((f 0+B*tail)/B) = true at hchk
    have hchecks := Bool.and_eq_true_iff.mp hchk
    have h₁ := of_decide_eq_true hchecks.1
    have h₂ := hchecks.2
    have hpos : 0<B := by omega
    have h0 := hH 0 (Nat.zero_lt_succ _)
    have hlow : -(H:ℤ) ≤ f 0 := by omega
    have hhigh : f 0 ≤ (H:ℤ) := by omega
    rw [Int.add_mul_emod_self_left] at h₁
    have hsign : 0 ≤ f 0 := by
      by_contra! hneg
      have hneg' : 0 ≤ f 0+B := by omega
      have hz : f 0+B < B := by omega
      have he := Int.emod_eq_of_lt hneg' hz
      rw [Int.add_emod_right] at he
      omega
    have hab : f 0 < B := by omega
    rw [Int.add_mul_ediv_left _ _ hpos.ne',Int.ediv_eq_zero_of_lt hsign hab,zero_add] at h₂
    intro i hi
    cases i with
    | zero => exact hsign
    | succ i => exact ih (fun i => f (i+1)) (fun k hk => hH (k+1) (by omega)) h₂ i (by omega)

def ZExpr.packedCheck (e : ZExpr) : Bool :=
  let B : ℤ := 2*(e.height:ℤ)+1
  digitsSmall e.height B 1792 (e.evaluate B (B^32) (B^256))

theorem ZExpr.nonneg_of_packed (e : ZExpr) (hd : e.grade.bounded ⟨31,7,6⟩)
    (hc : e.packedCheck = true) {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0≤e.evaluate x y z := by
  let B : ℤ := 2*(e.height:ℤ)+1
  let f := coefficient e.terms
  have H (i : ℕ) (hi : i < 1792) : standardValue B (B^32) (B^256) i = B^i := by
    unfold standardValue
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  have hp : e.evaluate B (B^32) (B^256) = radix B f 1792 := by
    rw [← expression_grouped _ _ _ e hd,radix_eq_sum]
    apply sum_congr rfl
    intro i hi
    simp only [Int.cast_id,H i (mem_range.mp hi),f]
  change digitsSmall _ B _ (e.evaluate B (B^32) (B^256)) = true at hc
  rw [hp] at hc
  have hall := nonneg_digits e.height B (by dsimp [B]; omega) f 1792
    (fun i _ => (coefficient_bound e.terms i).trans (mass_terms e).le) hc
  rw [← expression_grouped _ _ _ e hd]
  apply sum_nonneg
  intro i hi
  have hc' : 0 ≤ f i := hall i (mem_range.mp hi)
  have hv : 0 ≤ standardValue x y z i := by unfold standardValue; positivity
  apply mul_nonneg _ hv
  exact_mod_cast hc'

end
end ShiftedAuction.BoxArithmetic
