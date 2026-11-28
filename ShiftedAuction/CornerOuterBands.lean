module
public import ShiftedAuction.CornerBandGluing
import Mathlib.Tactic

/-! # Regular representatives on the lower exterior bands

Only the denominator of each radial or tail factor needs a continuation
at zero. Each representative agrees on an entire closed band, including
its two boundary traces.
-/
namespace ShiftedAuction.Boundary
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal


private def safeLevel (s : ℝ) := positiveLevel (1/8) s
private theorem level_pos : (0:ℝ) < 1/8 := by norm_num
private theorem reg_level : LocallyC11 safeLevel := LocallyC11.of_contDiff (contDiff_positiveLevel _)
private theorem level_ne (s : ℝ) : safeLevel s ≠ 0 := (positiveLevel_pos level_pos s).ne'
private theorem prim_ne (s : ℝ) : outerPrimitive (safeLevel s) ≠ 0 :=
  (OuterField.primitive_pos (positiveLevel_pos level_pos s)).ne'

private def safeRadial (s p : ℝ) := (1-s)*(s-p)*(1/2)*(safeLevel s)⁻¹
private def safeTail (s p : ℝ) := 1-outerPrimitive p*(outerPrimitive (safeLevel s))⁻¹
private def safeStrip (s p x : ℝ) := (1-s+p)*outerProfile (p-x)-
  outerProfile (s-x)*safeTail s (s-p)+(1-s)*outerProfile x*safeTail s p
private def blend (w : ℝ → ℝ) (s p x : ℝ) := (1-w s)*safeRadial s p+w s*safeStrip s p x
private def blendStream (w : ℝ → ℝ) (l h : ℝ × ℝ) :=
  blend w (h.1+h.2) h.1 l.1-blend w (h.1+h.2) h.2 l.2

private theorem regular_blend {w : ℝ → ℝ} (hw : LocallyC11 w) (l : ℝ × ℝ) :
    LocallyC11 (blendStream w l) := by
  have hp : LocallyC11 (fun s => (outerPrimitive (safeLevel s))⁻¹) :=
    LocallyC11.inv_scalar (locallyC11_primitive.comp reg_level) prim_ne
  have hi := LocallyC11.inv_scalar reg_level level_ne
  have simple (s p : ℝ × ℝ → ℝ) (x : ℝ) (hs : ContDiff ℝ 2 s) (hp' : ContDiff ℝ 2 p) :
      LocallyC11 (fun q => blend w (s q) (p q) x) := by
    have hs' := LocallyC11.of_contDiff hs
    have hconst (r : ℝ) : LocallyC11 (fun _ : ℝ × ℝ => r) := LocallyC11.of_contDiff contDiff_const
    have htail (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ 2 g) : LocallyC11 (fun q => safeTail (s q) (g q)) :=
      (hconst 1).sub ((locallyC11_primitive.comp (LocallyC11.of_contDiff hg)).mul (hp.comp hs'))
    have hr : LocallyC11 (fun q => safeRadial (s q) (p q)) :=
      (LocallyC11.of_contDiff (show ContDiff ℝ 2 (fun q => (1-s q)*(s q-p q)*(1/2)) by fun_prop)).mul (hi.comp hs')
    have hstrip : LocallyC11 (fun q => safeStrip (s q) (p q) x) := by
      apply LocallyC11.add
      · apply LocallyC11.sub
        · exact (LocallyC11.of_contDiff (show ContDiff ℝ 2 (fun q => 1-s q+p q) by fun_prop)).mul
            (locallyC11_profile.comp (LocallyC11.of_contDiff (hp'.sub contDiff_const)))
        · exact (locallyC11_profile.comp (LocallyC11.of_contDiff (hs.sub contDiff_const))).mul
            (htail _ (hs.sub hp'))
      · exact (LocallyC11.of_contDiff (show ContDiff ℝ 2 (fun q => (1-s q)*outerProfile x) by fun_prop)).mul
          (htail p hp')
    exact (((hconst 1).sub (hw.comp hs')).mul hr).add ((hw.comp hs').mul hstrip)
  exact (simple _ _ _ (contDiff_fst.add contDiff_snd) contDiff_fst).sub
    (simple _ _ _ (contDiff_fst.add contDiff_snd) contDiff_snd)

private theorem blend_eq {s : ℝ} (hs : 1/8 ≤ s) (w : ℝ → ℝ) (p x : ℝ) :
    blend w s p x = (1-w s)*OuterField.radial s p+w s*OuterField.strip s p x := by
  have hsafe : safeLevel s=s := positiveLevel_eq level_pos hs
  simp only [blend,safeRadial,safeStrip,safeTail,hsafe,OuterField.radial,OuterField.strip,OuterField.tail]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private def Family (w : ℝ → ℝ) (l : ℝ × ℝ) (v : ℝ × ℝ → ℝ) (a b : ℝ) :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b →
    BandBalance x y (fun q => fderiv ℝ v q (OuterField.field w q l)) v
      (streamTrace (fun q => OuterField.stream w q l) v)

private theorem family_join {w : ℝ → ℝ} {l : ℝ × ℝ} {v : ℝ × ℝ → ℝ} {a b d : ℝ}
    (left : Family w l v a b) (right : Family w l v b d) :
    Family w l v a d := by
  intro x y hx hxy hy
  by_cases h : y ≤ b
  · exact left x y hx hxy h
  by_cases hx' : b ≤ x
  · exact right x y hx' hxy hy
  exact BandBalance.join (le_of_not_ge hx') (le_of_not_ge h)
    (left x b hx (le_of_not_ge hx') le_rfl) (right b y le_rfl (le_of_not_ge h) hy)

private theorem blending_band {W w : ℝ → ℝ} {l : ℝ × ℝ} {a b : ℝ}
    (ha : 1/8 ≤ a) (hb : b ≤ 1/5) (hr : 1/3 ≤ OuterField.rho l)
    (hw : LocallyC11 w) (hweight : ∀ s ∈ Icc a b,W s = w s)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) : Family W l v a b := by
  intro x y hx hxy hy
  apply actual_band_balance (level_pos.trans_le (ha.trans hx)) hxy (hy.trans (hb.trans (by norm_num)))
    hr (regular_blend hw l) hv
  intro q hq
  have hpos := ha.trans (hx.trans hq.1)
  have hu := hq.2.trans (hy.trans hb)
  simp only [OuterField.stream,if_neg (not_lt.mpr hr),OuterField.sumValue,OuterField.alpha,if_pos hu,
    hweight _ ⟨hx.trans hq.1,hq.2.trans hy⟩,blendStream,blend_eq hpos]

private theorem affine_band {W : ℝ → ℝ} {l : ℝ × ℝ} {a b A B : ℝ}
    (ha : 1/8 ≤ a) (hb : b ≤ 1/5) (hr : 1/3 ≤ OuterField.rho l)
    (he : ∀ s ∈ Icc a b,W s = A+B*(s-a))
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) : Family W l v a b := by
  apply blending_band ha hb hr (w := fun s => A+B*(s-a)) _ he hv
  apply LocallyC11.of_contDiff
  fun_prop

private theorem common_table_family {W : ℝ → ℝ} {l : ℝ × ℝ}
    (hW : ∀ s, 11/80 ≤ s → W s=tableWeight s) (hr : 1/3 ≤ OuterField.rho l)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) : Family W l v (11/80) 1 := by
  have affine (a b A B : ℝ) (ha : 11/80 ≤ a) (hb : b ≤ 1/5)
      (he : ∀ s ∈ Icc a b,tableWeight s = A+B*(s-a)) : Family W l v a b := by
    exact affine_band (A := A) (B := B) ((show (1/8:ℝ) ≤ 11/80 by norm_num).trans ha) hb hr
      (fun s h => (hW s (ha.trans h.1)).trans (he s h)) hv
  have s2 : Family W l v (11/80) (3/20) := by
    apply affine _ _ (257/800) (37/2) le_rfl (by norm_num)
    rintro s ⟨h1,h2⟩
    unfold tableWeight
    split_ifs <;> linarith
  have s3 : Family W l v (3/20) (13/80) := by
    apply affine _ _ (221/400) (27/2) (by norm_num) (by norm_num)
    rintro s ⟨h1,h2⟩
    unfold tableWeight
    split_ifs <;> linarith
  have s4 : Family W l v (13/80) (7/40) := by
    apply affine _ _ (577/800) (99/10) (by norm_num) (by norm_num)
    rintro s ⟨h1,h2⟩
    unfold tableWeight
    split_ifs <;> linarith
  have s5 : Family W l v (7/40) (19/100) := by
    apply affine _ _ (169/200) (27/4) (by norm_num) (by norm_num)
    rintro s ⟨h1,h2⟩
    unfold tableWeight
    split_ifs <;> linarith
  have s6 : Family W l v (19/100) (1/5) := by
    apply affine _ _ (757/800) (43/8) (by norm_num) le_rfl
    rintro s ⟨h1,h2⟩
    unfold tableWeight
    split_ifs <;> linarith
  have last : Family W l v (1/5) 1 := by
    intro x y hx hxy hy
    let w := fun _ : ℝ => (1:ℝ)
    apply actual_band_balance ((show (0:ℝ) < 1/5 by norm_num).trans_le hx) hxy hy hr
      (regular_blend (show LocallyC11 w from .of_contDiff contDiff_const) l) hv
    intro q hq
    have hp := hx.trans hq.1
    have hs := (show (1/8:ℝ) ≤ 1/5 by norm_num).trans hp
    have al (s p r : ℝ) (h5 : 1/5 ≤ s) (h1 : s ≤ 1) :
        OuterField.alpha W s p r = OuterField.strip s p r := by
      unfold OuterField.alpha
      by_cases h : s ≤ 1/5
      · have val : W s=1 := by
          rw [le_antisymm h h5,hW _ (by norm_num)]
          norm_num [tableWeight]
        rw [if_pos h,val]
        ring
      · rw [if_neg h,if_pos h1]
    simp only [OuterField.stream,if_neg (not_lt.mpr hr),OuterField.sumValue,al _ _ _ hp (hq.2.trans hy),
      blendStream,blend_eq hs,w,sub_self,zero_mul,zero_add,one_mul]
  exact family_join s2 (family_join s3 (family_join s4 (family_join s5 (family_join s6 last))))

theorem reserve_outer_subband {l : ℝ × ℝ} (hr : 1/3 ≤ OuterField.rho l)
    {a b : ℝ} (ha : interfaceLevel ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    BandBalance a b (fun q => fderiv ℝ v q (OuterField.field outerWeight q l)) v
      (streamTrace (fun q => OuterField.stream outerWeight q l) v) := by
  let W := fun s => 1-Real.exp ((1/(safeLevel s)^2-interfaceInv^2)/26)
  have hW : ContDiff ℝ 2 W := by
    have hsl : ContDiff ℝ 2 safeLevel := contDiff_positiveLevel _
    unfold W
    fun_prop (disch := intro x; exact pow_ne_zero _ (level_ne x))
  have start : Family outerWeight l v interfaceLevel (11/80) := by
    apply blending_band interfaceLevel_bounds.1.le (by norm_num) hr (.of_contDiff hW) _ hv
    intro s hs
    change outerWeight s = 1-Real.exp ((1/(positiveLevel (1/8) s)^2-interfaceInv^2)/26)
    rw [positiveLevel_eq level_pos (interfaceLevel_bounds.1.le.trans hs.1)]
    change outerWeight s = interfaceWeight s
    rcases lt_or_eq_of_le hs.2 with h|rfl
    · exact if_pos h
    · simpa only [outerWeight,lt_self_iff_false,if_false] using weight_matches_table.symm
  have tail := common_table_family (W := outerWeight) (fun _ h => if_neg (not_lt.mpr h)) hr hv
  exact family_join start tail a b ha hab hb

theorem lower_outer_balance {l : ℝ × ℝ} (hr : 1/3 ≤ OuterField.rho l)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    BandBalance interfaceLevel 1 (fun q => fderiv ℝ v q (OuterField.field outerWeight q l)) v
      (streamTrace (fun q => OuterField.stream outerWeight q l) v) :=
  reserve_outer_subband hr le_rfl (interfaceLevel_bounds.2.le.trans (by norm_num)) le_rfl hv

private theorem radial_family {a : ℝ} (ha : 0 < a) {l : ℝ × ℝ}
    (hr : 1/3 ≤ OuterField.rho l) {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    Family tableWeight l v a (1/8) := by
  intro x y hx hxy hy
  let R := fun h : ℝ × ℝ =>
    (1-(h.1+h.2))*(h.2-h.1)/(2*positiveLevel a (h.1+h.2))
  have hR : ContDiff ℝ 2 R := by
    have hsl := contDiff_positiveLevel a
    unfold R
    fun_prop (disch := intro t; exact mul_ne_zero (by norm_num) (positiveLevel_pos ha _).ne')
  apply actual_band_balance (ha.trans_le hx) hxy (hy.trans (by norm_num)) hr (.of_contDiff hR) hv
  intro q hq
  have h0 := hx.trans hq.1
  have h8 := hq.2.trans hy
  have h5 := h8.trans (show (1/8:ℝ) ≤ 1/5 by norm_num)
  have hw : tableWeight (q.1+q.2)=0 := if_pos h8
  simp only [OuterField.stream,if_neg (not_lt.mpr hr),OuterField.sumValue,OuterField.alpha,
    if_pos h5,hw,sub_zero,one_mul,zero_mul,add_zero,R,positiveLevel_eq ha h0,OuterField.radial]
  ring

theorem mustSell_outer_subband {l : ℝ × ℝ} (hr : 1/3 ≤ OuterField.rho l)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    {v : ℝ × ℝ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    BandBalance a b (fun q => fderiv ℝ v q (OuterField.field tableWeight q l)) v
      (streamTrace (fun q => OuterField.stream tableWeight q l) v) := by
  have first : Family tableWeight l v (1/8) (11/80) := by
    apply affine_band (A := 0) (B := 257/10) le_rfl (by norm_num) hr _ hv
    rintro s ⟨h1,h2⟩
    unfold tableWeight
    split_ifs <;> linarith
  have tail := common_table_family (W := tableWeight) (fun _ _ => rfl) hr hv
  exact family_join (radial_family ha hr hv) (family_join first tail) a b le_rfl hab hb

end
end
end ShiftedAuction.Boundary
