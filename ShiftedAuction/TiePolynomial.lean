module

public import ShiftedAuction.LowTieDefinitions
public import ShiftedAuction.BoxExpressions

/-! # Tie slack for the six linear pieces in the low-level certificate -/

namespace ShiftedAuction

@[expose] public section
noncomputable section

structure TransitionPiece where
  lower : ℝ
  upper : ℝ
  initial : ℝ
  slope : ℝ

def TransitionPiece.weight (piece : TransitionPiece) (s : ℝ) : ℝ :=
  piece.initial + piece.slope*(s-piece.lower)

def transitionPieces : List TransitionPiece :=
  [⟨1/8, 11/80, 0, 257/10⟩, ⟨11/80, 3/20, 257/800, 37/2⟩,
   ⟨3/20, 13/80, 221/400, 27/2⟩, ⟨13/80, 7/40, 577/800, 99/10⟩,
   ⟨7/40, 19/100, 169/200, 27/4⟩, ⟨19/100, 1/5, 757/800, 43/8⟩]

def blendNum (s p q w dw : ℝ) : ℝ :=
  (1-w)*radialNum s p q*bandPrimitive s^2 + w*pureNum s p q*s^2
    - dw*(2-s)*correctionNum s p q*s*bandPrimitive s

theorem blendNum_eq {s p q w dw : ℝ} (hs : s ≠ 0) (hi : bandPrimitive s ≠ 0) :
    mixingSlack s p q w dw * (s^2*bandPrimitive s^2) = blendNum s p q w dw := by
  unfold mixingSlack blendNum
  rw [← radialNum_eq hs, ← pureNum_eq hi, ← correctionNum_eq hs hi]
  ring

open BoxArithmetic

def polyP (x : Expr) : Expr :=
  let y := Expr.scalar 3*x
  Expr.scalar (1/64) * (Expr.scalar 16-Expr.scalar 27*y+Expr.scalar 14*y^3-Expr.scalar 3*y^5)

def polyI (x : Expr) : Expr :=
  let y := Expr.scalar 3*x
  Expr.scalar (1/384) * y * (Expr.scalar 32-Expr.scalar 27*y+Expr.scalar 7*y^3-y^5)

def polyK (x : Expr) : Expr :=
  Expr.scalar (9/64)*(Expr.scalar 1-Expr.scalar 9*x^2)*(Expr.scalar 9-Expr.scalar 45*x^2)

@[simp] theorem evalP (v : Expr) (x y z : ℝ) :
    (polyP v).real x y z = bandProfile (v.real x y z) := by
  simp [polyP,bandProfile]
  <;> ring

@[simp] theorem evalI (v : Expr) (x y z : ℝ) :
    (polyI v).real x y z = bandPrimitive (v.real x y z) := by
  simp [polyI,bandPrimitive]
  <;> ring

@[simp] theorem evalK (v : Expr) (x y z : ℝ) :
    (polyK v).real x y z = bandSlopeMagnitude (v.real x y z) := by
  simp [polyK,bandSlopeMagnitude]

def polyPure (s p q : Expr) : Expr :=
  let i := polyI s
  let e := p-q
  (.scalar (1/2) - .scalar (3/2)*e - polyP e + (Expr.scalar 1-p)*polyK e)*i^2
    + (polyP (s-q)+polyK (s-q))*(i-polyI (s-p))*i
    - (polyP q+polyK q)*(i-polyI p)*i
    + (Expr.scalar 2-s)*polyP (s-q)*(polyP (s-p)*i-polyP s*polyI (s-p))
    + (Expr.scalar 2-s)*polyP s*polyP q*polyI p

def polyRadial (s p q : Expr) := p*(Expr.scalar 1-.scalar (3/2)*s^2)+.scalar (3/2)*q*s^2

def polyCorrection (s p q : Expr) :=
  let i := polyI s
  .scalar (1/2)*(s-p)*i-s*polyP (p-q)*i+
    s*polyP (s-q)*(i-polyI (s-p))-s*polyP q*(i-polyI p)

@[simp] theorem evalPure (s p q : Expr) (x y z : ℝ) :
    (polyPure s p q).real x y z = pureNum (s.real x y z) (p.real x y z) (q.real x y z) := by
  simp [polyPure,pureNum]
  <;> first | ring_nf <;> simp | trivial

@[simp] theorem evalRadial (s p q : Expr) (x y z : ℝ) :
    (polyRadial s p q).real x y z = radialNum (s.real x y z) (p.real x y z) (q.real x y z) := by
  simp [polyRadial,radialNum]
  <;> ring

@[simp] theorem evalCorr (s p q : Expr) (x y z : ℝ) :
    (polyCorrection s p q).real x y z = correctionNum (s.real x y z) (p.real x y z) (q.real x y z) := by
  simp [polyCorrection,correctionNum]
  <;> ring

def piecePolynomial (a b w₀ L : ℚ) : Expr :=
  let s := Expr.scalar a + Expr.scalar (b-a)*Expr.first
  let p := Expr.second*s
  let q := Expr.third*s
  let w := Expr.scalar w₀ + Expr.scalar L*(s-Expr.scalar a)
  (Expr.scalar 1-w)*polyRadial s p q*(polyI s)^2 + w*polyPure s p q*s^2
    - Expr.scalar L*(Expr.scalar 2-s)*polyCorrection s p q*s*polyI s

theorem evalPiece (a b w₀ L : ℚ) (x y z : ℝ) :
    (piecePolynomial a b w₀ L).real x y z =
      let s := (a:ℝ)+((b:ℝ)-a)*x
      blendNum s (y*s) (z*s) ((w₀:ℝ)+L*(s-a)) L := by
  simp [piecePolynomial,blendNum,Expr.real]

def rationalPieces : List (ℚ × ℚ × ℚ × ℚ) :=
  [(1/8,11/80,0,257/10), (11/80,3/20,257/800,37/2),
   (3/20,13/80,221/400,27/2), (13/80,7/40,577/800,99/10),
   (7/40,19/100,169/200,27/4), (19/100,1/5,757/800,43/8)]

def realizePiece (t : ℚ × ℚ × ℚ × ℚ) : TransitionPiece :=
  ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩

theorem pieces_agree : rationalPieces.map realizePiece = transitionPieces := by
  norm_num [rationalPieces,realizePiece,transitionPieces]

theorem piece_weight_eq_table {piece : TransitionPiece} (hpiece : piece ∈ transitionPieces)
    {s : ℝ} (hlo : piece.lower ≤ s) (hhi : s ≤ piece.upper) :
    piece.weight s = tableWeight s := by
  simp only [transitionPieces, List.mem_cons, List.not_mem_nil, or_false] at hpiece
  rcases hpiece with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp [TransitionPiece.weight, tableWeight] at * <;>
    split_ifs <;> linarith

end
end
end ShiftedAuction
