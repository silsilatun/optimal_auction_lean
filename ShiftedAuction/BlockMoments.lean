module
public import ShiftedAuction.TopCorrection
import Mathlib.Tactic

/-! The upper-corner density after the two one-dimensional loss estimates.
Taking Bernstein coefficients only in the common radius leaves three variables. -/
namespace ShiftedAuction.BlockDensity
@[expose] public section
noncomputable section
open Set

def moments (i j : ℕ) : ℚ := (i.choose j : ℚ) / (5 : ℕ).choose j

def scaledLoss (p₁ p₂ p₃ p₄ p₅ x b : ℝ) :=
  (14*p₂*b^2-5*p₄*b^4)/9 - (14*p₂-5*p₄)/9*(b-x)^2 +
  (p₁-(14*p₃*b^2-5*p₅*b^4)/9)*(3*x-9*x^2/5)

/-- D and G in the signed imbalance coordinates a=2A−1 and b=2B−1. -/
def divergenceTerm (t a b : ℝ) :=
  (t*(24+27*b^2)*(1-a*b)+t^2*((3-27*b^2)*(1+a^2)+(12+36*b^2)*a*b))/14

def correctionTerm (t a b : ℝ) :=
  (-t*(24+9*b^2)*a*b + t^2*((9-27*b^2)*a^2/2+(9*b^2-3)/2+(9*b^2-3)*a*b))/14

def momentFloor (p₁ p₂ p₃ p₄ p₅ t A B : ℝ) :=
  3-81/64*(scaledLoss p₁ p₂ p₃ p₄ p₅ (t*A) B +
    scaledLoss p₁ p₂ p₃ p₄ p₅ (t*(1-A)) (1-B))
    -(1-(2*p₁+p₂)/3)*divergenceTerm t (2*A-1) (2*B-1)
    -2*(p₁+p₂)/3*correctionTerm t (2*A-1) (2*B-1)

def coefficient (i : ℕ) (t A B : ℝ) := momentFloor
  (moments i 1) (moments i 2) (moments i 3) (moments i 4) (moments i 5) t A B

theorem momentFloor_mirror (p₁ p₂ p₃ p₄ p₅ t A B : ℝ) :
    momentFloor p₁ p₂ p₃ p₄ p₅ t (1-A) (1-B) = momentFloor p₁ p₂ p₃ p₄ p₅ t A B := by
  simp only [momentFloor,sub_sub_cancel]
  have h₁ : 2*(1-A)-1 = -(2*A-1) := by ring
  have h₂ : 2*(1-B)-1 = -(2*B-1) := by ring
  rw [h₁,h₂]
  simp only [divergenceTerm,correctionTerm,even_two.neg_pow,neg_mul, mul_neg,neg_neg]
  ring

private def bern (z a b c d e f : ℝ) :=
  (1-z)^5*a + 5*z*(1-z)^4*b + 10*z^2*(1-z)^3*c + 10*z^3*(1-z)^2*d +
  5*z^4*(1-z)*e + z^5*f

private theorem bern_lower {z m a b c d e f : ℝ} (h : z ∈ Icc 0 1)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (hd : m ≤ d) (he : m ≤ e) (hf : m ≤ f) :
    m ≤ bern z a b c d e f := by
  have hz := h.1
  have ho := sub_nonneg.mpr h.2
  have hi : bern z a b c d e f - m = bern z (a-m) (b-m) (c-m) (d-m) (e-m) (f-m) := by
    unfold bern; ring
  rw [← sub_nonneg,hi]
  unfold bern
  positivity

private theorem bern_linear (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (z : ℝ)
    (a b c d e g : ℝ)
    (h : ∀ p q r s t, f p q r s t = a+b*p+c*q+d*r+e*s+g*t) :
    f z (z^2) (z^3) (z^4) (z^5) =
    bern z (f 0 0 0 0 0) (f (1/5) 0 0 0 0) (f (2/5) (1/10) 0 0 0)
      (f (3/5) (3/10) (1/10) 0 0) (f (4/5) (3/5) (2/5) (1/5) 0) (f 1 1 1 1 1) := by
  simp only [h,bern]
  ring

private theorem momentFloor_affine (t A B : ℝ) :
    ∃ a b c d e g : ℝ, ∀ p q r s v : ℝ, momentFloor p q r s v t A B = a+b*p+c*q+d*r+e*s+g*v := by
  let f := fun p q r s v => momentFloor p q r s v t A B
  let a := f 0 0 0 0 0
  refine ⟨a,f 1 0 0 0 0-a,f 0 1 0 0 0-a,f 0 0 1 0 0-a,
    f 0 0 0 1 0-a,f 0 0 0 0 1-a,?_⟩
  intro p q r s v
  dsimp only [a,f,momentFloor,scaledLoss]
  ring

theorem lower_of_coefficients {m z t A B : ℝ} (hz : z ∈ Icc 0 1)
    (h : ∀ i : Fin 6, m ≤ coefficient i t A B) :
    m ≤ momentFloor z (z^2) (z^3) (z^4) (z^5) t A B := by
  obtain ⟨a,b,c,d,e,g,ha⟩ := momentFloor_affine t A B
  rw [bern_linear (fun p q r s v => momentFloor p q r s v t A B) z a b c d e g ha]
  apply bern_lower hz
  · simpa [coefficient,moments,Nat.choose] using h 0
  · convert h 1 using 1 <;> norm_num [coefficient,moments,Nat.choose]
  · convert h 2 using 1 <;> norm_num [coefficient,moments,Nat.choose]
  · convert h 3 using 1 <;> norm_num [coefficient,moments,Nat.choose]
  · convert h 4 using 1 <;> norm_num [coefficient,moments,Nat.choose]
  · convert h 5 using 1 <;> norm_num [coefficient,moments,Nat.choose]

end
end
end ShiftedAuction.BlockDensity
