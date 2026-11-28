module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact arithmetic used in the outer field. The bounds are evaluated from the profile
polynomials and the endpoints of the six intervals in MB2. -/
namespace ShiftedAuction.OuterBounds

@[expose] public section

def j (y : ℚ) := 32 - 27*y + 7*y^3 - y^5
def mass (s : ℚ) := 3*s * j (3*s) / 384
def profile (s : ℚ) :=
  let y := 3*s
  1/4 - (27*y - 14*y^3 + 3*y^5)/64
def k (s : ℚ) :=
  let y := 3*s
  9/64 * (1-y^2) * (9-5*y^2)
def kappaPrime (s : ℚ) := 27/16 * (3*s) * (7-5*(3*s)^2)
def k₀ : ℚ := 81/64

def hUpper (a b : ℚ) := (567/8 * mass b + (k₀/4 - profile b*k b)/mass a)/2

/-- The frozen lower bounds at the two ends of the tie, Appendix MB2, (R) and (S). -/
def frozen (a b : ℚ) : ℚ × ℚ :=
  let i := mass b
  let p := profile b
  let kb := k b
  let c₁ := kb*mass a + p^2
  let μ := max (p+kb) (97/64-(k₀+kappaPrime b)*b)
  let ρ := (1/4-k₀*b/2)/i
  let c₂ := p*(1/4-k₀*b/2)
  let addends := fun v => (p+kb)*p/i + (2-b)/i^2 * (p*(c₁+v) + a*kb*min c₁ v)
  (min (97/(256*i)-3/2) (-(k₀-kb)+μ/(4*i)) + addends (p/4),
   min (97*ρ/64-3/2-567*b/32) (-(k₀-kb)+ρ*μ) + addends c₂)

def blendPieces : List (ℚ × ℚ × ℚ) :=
  [(1/8,11/80,257/10), (11/80,3/20,37/2), (3/20,13/80,27/2),
   (13/80,7/40,99/10), (7/40,19/100,27/4), (19/100,1/5,43/8)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
/-- All six slopes meet (R); both frozen bounds used by the endpoint argument have
the required signs. The arithmetic is reduced by the Lean kernel. -/
theorem mb2_endpoints (a b slope : ℚ) (h : (a,b,slope) ∈ blendPieces) :
    0 < (2-a)*b*hUpper a b ∧
    slope * ((2-a)*b*hUpper a b) < (frozen a b).1 ∧
    (frozen a b).1 < 1/b^2-3/2 ∧ 0 < (frozen a b).2 := by
  simp only [blendPieces, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num [hUpper, frozen, mass, j, profile, k, k₀, kappaPrime, min_def, max_def]

def cubic (a b c d x : ℝ) :=
  a*(1-x)^3 + b*3*x*(1-x)^2 + c*3*x^2*(1-x) + d*x^3

private theorem cubic_nonneg {a b c d x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : x ≤ 1) : 0 ≤ cubic a b c d x := by
  have : 0 ≤ 1-x := sub_nonneg.mpr hy
  unfold cubic
  positivity

private theorem cubic_bounds {a b c d x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1)
    (ha : a ∈ Set.Icc (-9) 17) (hb : b ∈ Set.Icc (-9) 17)
    (hc : c ∈ Set.Icc (-9) 17) (hd : d ∈ Set.Icc (-9) 17) :
    cubic a b c d x ∈ Set.Icc (-9) 17 := by
  have h₁ := cubic_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1)
    (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hd.1) hx hy
  have h₂ := cubic_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
    (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hd.2) hx hy
  unfold cubic at *
  constructor <;> nlinarith only [h₁, h₂]

/-- The convex combination of the three top-block cubics is in [-9,17]. -/
theorem top_block_bounds {x u v : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ 1) :
    (1-u-v)*(17-53*x+72*x^2-36*x^3) + u*(1+23*x-36*x^2+12*x^3) +
      v*(13+3*x-72*x^2+60*x^3) ∈ Set.Icc (-9) 17 := by
  have range (a b c d : ℝ) (ha : a ∈ Set.Icc (-9) 17) (hb : b ∈ Set.Icc (-9) 17)
      (hc : c ∈ Set.Icc (-9) 17) (hd : d ∈ Set.Icc (-9) 17) :=
    cubic_bounds hx.1 hx.2 ha hb hc hd
  have A := range 17 (-2/3) (17/3) 0 (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have B := range 1 (26/3) (13/3) 0 (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have C := range 13 14 (-9) 4 (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have hw : 0 ≤ 1-u-v := by linarith
  have lower := add_le_add (add_le_add (mul_le_mul_of_nonneg_left A.1 hw)
    (mul_le_mul_of_nonneg_left B.1 hu)) (mul_le_mul_of_nonneg_left C.1 hv)
  have upper := add_le_add (add_le_add (mul_le_mul_of_nonneg_left A.2 hw)
    (mul_le_mul_of_nonneg_left B.2 hu)) (mul_le_mul_of_nonneg_left C.2 hv)
  unfold cubic at lower upper
  constructor <;> nlinarith only [lower, upper]

end
end ShiftedAuction.OuterBounds
