module
public import ShiftedAuction.BoxExpressions
public import ShiftedAuction.PackedCoefficients

/-! Clear denominators after substituting t/(1+t) in each cube coordinate.
The representation records the three exponents and a common positive
integer denominator. Addition raises each exponent only as far as necessary. -/
namespace ShiftedAuction.BoxArithmetic
@[expose] public section
open Set

def ZExpr.power (e : ZExpr) : ℕ → ZExpr
  | 0 => .lit 1
  | n+1 => .mul (e.power n) e

theorem evaluate_power {R} [Ring R] (x y z : R) (e : ZExpr) (n : ℕ) :
    (e.power n).evaluate x y z = (e.evaluate x y z)^n := by
  induction n with
  | zero => simp [ZExpr.power,ZExpr.evaluate]
  | succ n ih => simp [ZExpr.power,ZExpr.evaluate,ih,pow_succ]

def factors (d : Exponents) : ZExpr :=
  .mul (.mul ((ZExpr.add (.lit 1) .X).power d.x) ((ZExpr.add (.lit 1) .Y).power d.y))
    ((ZExpr.add (.lit 1) .Z).power d.z)
def Exponents.diff (a b : Exponents) : Exponents := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
noncomputable def factorValue (d : Exponents) (x y z : ℝ) :=
  (1+x)^d.x*(1+y)^d.y*(1+z)^d.z

theorem evaluate_factors (d : Exponents) (x y z : ℝ) :
    (factors d).evaluate x y z = factorValue d x y z := by
  simp [factors,factorValue,ZExpr.evaluate,evaluate_power]

theorem factor_positive (d : Exponents) {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0 < factorValue d x y z := by unfold factorValue; positivity

theorem factor_plus (a b : Exponents) (x y z : ℝ) :
    factorValue (a.plus b) x y z = factorValue a x y z * factorValue b x y z := by
  simp [factorValue,Exponents.plus,pow_add]
  ring

theorem factor_diff (a b : Exponents) (hab : a.bounded b) (x y z : ℝ) :
    factorValue (b.diff a) x y z * factorValue a x y z = factorValue b x y z := by
  rw [← factor_plus]
  congr 1
  cases a
  cases b
  simp_all [Exponents.bounded,Exponents.plus,Exponents.diff,Nat.sub_add_cancel]

structure Form where
  num : ZExpr
  den : ℕ
  exp : Exponents

def Form.plus (a b : Form) : Form :=
  let d := a.den.lcm b.den
  let e := a.exp.join b.exp
  let up := fun (v : Form) => ZExpr.mul (.mul (.lit (d/v.den : ℕ)) (factors (e.diff v.exp))) v.num
  ⟨.add (up a) (up b),d,e⟩
def Form.negative (a : Form) : Form := ⟨.neg a.num,a.den,a.exp⟩
def Form.times (a b : Form) : Form := ⟨.mul a.num b.num,a.den*b.den,a.exp.plus b.exp⟩
def scalarForm (q : ℚ) : Form := ⟨.lit q.num,q.den,⟨0,0,0⟩⟩
def Form.power (a : Form) : ℕ → Form
  | 0 => scalarForm 1
  | n+1 => (a.power n).times a
def Expr.integerForm : Expr → Form
  | .scalar q => scalarForm q
  | .first => ⟨.X,1,⟨1,0,0⟩⟩
  | .second => ⟨.Y,1,⟨0,1,0⟩⟩
  | .third => ⟨.Z,1,⟨0,0,1⟩⟩
  | .add a b => a.integerForm.plus b.integerForm
  | .neg a => a.integerForm.negative
  | .mul a b => a.integerForm.times b.integerForm
  | .pow a n => a.integerForm.power n

noncomputable def Form.value (a : Form) (x y z : ℝ) :=
  a.num.evaluate x y z / ((a.den:ℝ)*factorValue a.exp x y z)

theorem plus_value (a b : Form) (ha : 0<a.den) (hb : 0<b.den) {x y z : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    (a.plus b).value x y z = a.value x y z+b.value x y z := by
  let d := a.den.lcm b.den
  let e := a.exp.join b.exp
  have hd : 0 < d := Nat.lcm_pos ha hb
  have hA : ((d/a.den:ℕ):ℝ)*a.den = (d:ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left ..)
  have hB : ((d/b.den:ℕ):ℝ)*b.den = (d:ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right ..)
  have hfa := factor_diff a.exp e ⟨le_max_left ..,le_max_left ..,le_max_left ..⟩ x y z
  have hfb := factor_diff b.exp e ⟨le_max_right ..,le_max_right ..,le_max_right ..⟩ x y z
  have pos (v : Form) (h : 0<v.den) : (0:ℝ) < v.den*factorValue v.exp x y z :=
    mul_pos (by exact_mod_cast h) (factor_positive _ hx hy hz)
  have he : (0:ℝ)<d*factorValue e x y z := mul_pos (by exact_mod_cast hd) (factor_positive _ hx hy hz)
  simp only [Form.value,Form.plus,ZExpr.evaluate,evaluate_factors,Int.cast_natCast]
  change (_ * factorValue (e.diff a.exp) x y z * a.num.evaluate x y z +
    _ * factorValue (e.diff b.exp) x y z * b.num.evaluate x y z) /
    ((d:ℝ)*factorValue e x y z) = _
  rw [add_div]
  congr 1
  · apply (div_eq_div_iff he.ne' (pos a ha).ne').mpr
    linear_combination a.num.evaluate x y z * factorValue e x y z * hA +
      ((d/a.den:ℕ):ℝ)*a.den*a.num.evaluate x y z*hfa
  · apply (div_eq_div_iff he.ne' (pos b hb).ne').mpr
    linear_combination b.num.evaluate x y z * factorValue e x y z * hB +
      ((d/b.den:ℕ):ℝ)*b.den*b.num.evaluate x y z*hfb

theorem times_value (a b : Form) (x y z : ℝ) :
    (a.times b).value x y z = a.value x y z*b.value x y z := by
  simp only [Form.times,Form.value,ZExpr.evaluate,Nat.cast_mul,factor_plus,div_eq_mul_inv,mul_inv_rev]
  ring

theorem scalar_value (q : ℚ) (x y z : ℝ) : (scalarForm q).value x y z = (q:ℝ) := by
  simpa [scalarForm,Form.value,factorValue,ZExpr.evaluate] using
    (Rat.cast_def q : (q:ℝ) = (q.num:ℝ)/q.den).symm

theorem power_form (a : Form) (n : ℕ) (x y z : ℝ) (hd : 0<a.den) :
    0<(a.power n).den ∧ (a.power n).value x y z = (a.value x y z)^n := by
  induction n with
  | zero => simp [Form.power,scalarForm,Form.value,ZExpr.evaluate,factorValue]
  | succ n ih =>
    exact ⟨Nat.mul_pos ih.1 hd,by rw [Form.power,times_value,ih.2,pow_succ]⟩

theorem integerForm_value (e : Expr) {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0<e.integerForm.den ∧
    e.integerForm.value x y z = e.real (x/(1+x)) (y/(1+y)) (z/(1+z)) := by
  induction e with
  | scalar q => exact ⟨q.den_pos,scalar_value q x y z⟩
  | first | second | third => simp [Expr.integerForm,Form.value,factorValue,ZExpr.evaluate,Expr.real]
  | add a b ha hb =>
    exact ⟨Nat.lcm_pos ha.1 hb.1,by rw [Expr.integerForm,plus_value _ _ ha.1 hb.1 hx hy hz,ha.2,hb.2,Expr.real]⟩
  | neg a ha =>
    exact ⟨ha.1,by simp [Expr.integerForm,Form.value,Form.negative,ZExpr.evaluate,Expr.real,← ha.2,neg_div]⟩
  | mul a b ha hb =>
    exact ⟨Nat.mul_pos ha.1 hb.1,by rw [Expr.integerForm,times_value,ha.2,hb.2,Expr.real]⟩
  | pow a n ha =>
    have H := power_form a.integerForm n x y z ha.1
    exact ⟨H.1,by rw [Expr.integerForm,H.2,ha.2,Expr.real]⟩

private theorem extend_cube (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 ≤ f x) {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ f x := by
  have H : closure (Ico (0:ℝ) 1) ⊆ {x | 0≤f x} :=
    closure_minimal (fun t ht => h t ht.1 ht.2) (isClosed_le continuous_const hf)
  rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)] at H
  exact H hx

theorem Expr.nonneg_packed_cube (e : Expr) (hd : e.integerForm.num.grade.bounded ⟨31,7,6⟩)
    (hc : e.integerForm.num.packedCheck = true) {x y z : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) : 0 ≤ e.real x y z := by
  apply extend_cube (fun t => e.real t y z) (e.continuous_real continuous_id continuous_const continuous_const) _ hx
  intro a ha ha'
  apply extend_cube (fun t => e.real a t z) (e.continuous_real continuous_const continuous_id continuous_const) _ hy
  intro b hb hb'
  apply extend_cube (fun t => e.real a b t) (e.continuous_real continuous_const continuous_const continuous_id) _ hz
  intro c hc₀ hc'
  let lift (t : ℝ) := t/(1-t)
  have pos {t : ℝ} (ht : 0≤t) (ht' : t<1) : 0≤lift t := div_nonneg ht (sub_nonneg.mpr ht'.le)
  have cancel {t : ℝ} (ht : 0≤t) (ht' : t<1) : lift t/(1+lift t)=t := by
    have h₁ := (sub_pos.mpr ht').ne'
    have h₂ : 1+lift t ≠ 0 := by linarith [pos ht ht']
    apply (div_eq_iff h₂).mpr
    dsimp [lift]
    field_simp [h₁]
    ring
  have H := integerForm_value e (pos ha ha') (pos hb hb') (pos hc₀ hc')
  rw [cancel ha ha',cancel hb hb',cancel hc₀ hc'] at H
  rw [← H.2]
  exact div_nonneg (e.integerForm.num.nonneg_of_packed hd hc (pos ha ha') (pos hb hb') (pos hc₀ hc'))
    (mul_nonneg (Nat.cast_nonneg _) (factor_positive _ (pos ha ha') (pos hb hb') (pos hc₀ hc')).le)

end
end ShiftedAuction.BoxArithmetic
