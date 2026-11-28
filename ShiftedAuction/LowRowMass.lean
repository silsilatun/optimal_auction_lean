import ShiftedAuction.LowCertificate
import ShiftedAuction.Rows

/-! The row deficit for a regular low winning level has total mass equal to the
actual diagonal slack. Monotone test functions then give the signed row inequality. -/
namespace ShiftedAuction.OuterField
noncomputable section
open Set Filter Topology

structure LowSigns (s w dw : ℝ) : Prop where
  row : ∀ p x : ℝ, p ∈ Icc 0 s → x ∈ Icc 0 s →
    0 ≤ 3/2+w*stripDensity s p x+dw*stripWeightDerivative s p x
  tie : ∀ p q : ℝ, p ∈ Icc 0 s → q ∈ Icc 0 s → 0 ≤ mixingSlack s p q w dw

theorem actual_low_tie_nonneg (w : ℝ → ℝ) {s p q dw : ℝ} (hs : 0<s) (hs' : s<1/3)
    (hp : p ∈ Icc 0 s) (hq : q ∈ Icc 0 s) (hw : HasDerivAt (activeWeight w) dw s)
    (H : LowSigns s (activeWeight w s) dw) :
    (field w (p,s-p) (q,s-q)).1 ≤ 3*q/2 := by
  rw [← sub_nonneg,low_actual_slack w hs hs' hp hq hw]
  exact H.tie p q hp hq

def lowRowDensity (s p w dw x : ℝ) := 3/2+w*stripDensity s p x+dw*stripWeightDerivative s p x

theorem continuous_lowRowDensity (s p w dw : ℝ) : Continuous (lowRowDensity s p w dw) := by
  unfold lowRowDensity stripDensity stripWeightDerivative bandTail bandProfile bandPrimitive
    bandSecond bandSlopeMagnitude
  simp only [div_eq_mul_inv]
  fun_prop

open MeasureTheory in
theorem actual_low_row_mass (w : ℝ → ℝ) {s p q dw : ℝ} (hs : 0<s) (hs' : s<1/3)
    (hp : p ∈ Icc 0 s) (hq : q ∈ Icc 0 s) (hw : HasDerivAt (activeWeight w) dw s) :
    Rows.rowMass q ((field w (p,s-p) (0,s-q)).1) 0 (lowRowDensity s p (activeWeight w s) dw) =
      mixingSlack s p q (activeWeight w s) dw := by
  let v := activeWeight w s
  let F := fun z => 3*z/2 - lowFirst s p z (s-q) v dw
  have hi := (bandPrimitive_pos_small hs hs'.le).ne'
  have H (z : ℝ) : HasDerivAt F (lowRowDensity s p v dw z) z := by
    have h₁ := (hasDerivAt_blendLevel_loser hi p z v dw).const_sub (3*p/2-1/2)
    have h₂ := (h₁.add_const (blendLevel s (s-p) (s-q) v dw)).add_const (blendPosition s (s-p) (s-q) v)
    have h := (((hasDerivAt_id z).const_mul (3:ℝ)).div_const 2).sub h₂
    convert h using 1
    · rfl
    · simp [lowRowDensity]
      ring
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=q)
    (fun t _ => H t) ((continuous_lowRowDensity s p v dw).intervalIntegrable _ _)
  rw [Rows.rowMass,low_field_first w hs hs' hp ⟨le_rfl,hs.le⟩ ⟨by linarith [hq.2],by linarith [hq.1]⟩ hw]
  change (∫ z in (0:ℝ)..q, lowRowDensity s p v dw z)-lowFirst s p 0 (s-q) v dw+0 = _
  rw [hInt]
  dsimp [F]
  linarith only [low_first_tie_slack hs.ne' hi p q v dw]

open MeasureTheory in
theorem actual_low_tested_row (w : ℝ → ℝ) {s p q dw : ℝ} (hs : 0<s) (hs' : s<1/3)
    (hp : p ∈ Icc 0 s) (hq : q ∈ Icc 0 s) (hw : HasDerivAt (activeWeight w) dw s)
    (H : LowSigns s (activeWeight w s) dw) {g : ℝ → ℝ}
    (hg : ContinuousOn g (uIcc 0 q)) (hm : MonotoneOn g (Icc 0 q)) (hg₀ : 0 ≤ g 0) :
    Rows.testedRow q ((field w (p,s-p) (0,s-q)).1) 0 (lowRowDensity s p (activeWeight w s) dw) g ≤ 0 := by
  apply Rows.testedRow_nonpos hq.1 ((continuous_lowRowDensity ..).intervalIntegrable _ _)
    (fun x hx => H.row p x hp ⟨hx.1,hx.2.trans hq.2⟩) hg hm hg₀ le_rfl
  rw [actual_low_row_mass w hs hs' hp hq hw]
  exact H.tie p q hp hq

end
end ShiftedAuction.OuterField
