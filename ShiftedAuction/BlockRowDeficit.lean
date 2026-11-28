module
public import ShiftedAuction.BlockRowField
public import ShiftedAuction.BlockRowLoss
public import ShiftedAuction.TopRows
public import ShiftedAuction.BlockMoments
import Mathlib.Tactic

/-! Comparison between the divergence of the installed field and the
polynomial lower bound on the upper block. -/

namespace ShiftedAuction.Rows
@[expose] public section
noncomputable section
open Set OuterField BlockDensity

private def n (y : ℝ) := y^2*(14-5*y^2)/9

private theorem k_eq_n (x : ℝ) : bandSlopeMagnitude x = (81/64)*(1-n (3*x)) := by
  unfold bandSlopeMagnitude n
  ring

private theorem scaled_quadratic {z d : ℝ} (hd : |d| ≤ 1) :
    n z*d^2 ≤ n (z*d) := by
  have hsq : d^2 ≤ 1 := by
    rcases abs_le.mp hd with ⟨hl,hu⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+d by linarith)]
  have h := mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg z) 2) (sq_nonneg d)) (sub_nonneg.mpr hsq)
  unfold n
  nlinarith only [h]

private theorem pure_loss_lower {s r x b : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1/3)
    (hx : x ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hxs : r*x ≤ s) :
    let z := 3*r
    (-(81/64):ℝ)*scaledLoss z (z^2) (z^3) (z^4) (z^5) x b ≤
      outerKappa (r*b-r*x) - outerKappa (r*b)*topTailDerivative s (r*x) := by
  dsimp only
  let z := 3*r
  have hpos := hs.le.trans hsr
  have hx0 := mul_nonneg hpos hx.1
  have hb0 := mul_nonneg hpos hb.1
  have hbr : r*b ≤ r := by simpa using mul_le_mul_of_nonneg_left hb.2 hpos
  have Hband {q : ℝ} (h : q ∈ Icc (-(1/3:ℝ)) (1/3)) := outer_on_band h.1 h.2
  have h₁ := Hband (q:=r*b-r*x) ⟨by linarith,by linarith⟩
  have h₂ := Hband (q:=r*b) ⟨by linarith,by linarith⟩
  have h₃ := Hband (q:=r*x) ⟨by linarith,by linarith⟩
  have h₄ := Hband (q:=s) ⟨by linarith,by linarith⟩
  let k := bandPrimitive (r*x)*(bandPrimitive s-s*bandProfile s)/(bandPrimitive s)^2
  have hBr : topTailDerivative s (r*x) = 1-k := by
    simp only [topTailDerivative,tail,h₃.2.1,h₄.1,h₄.2.1,k]
    have hi := (bandPrimitive_pos_small hs (hsr.trans hr)).ne'
    field_simp [hi]
    <;> ring
  have hnk : 0 ≤ 1-n (z*b) := by
    have h := (band_signs (v:=r*b) (by linarith) (by linarith)).2.2
    rw [k_eq_n,show 3*(r*b)=z*b by dsimp [z];ring] at h
    linarith only [h]
  have hm : (1-n (z*b))*k ≤ (1-n (z*b))*(z*(3*x-(9/5)*x^2)) :=
    mul_le_mul_of_nonneg_left (block_profile_loss_bound hs hsr hr hx) hnk
  have hn := scaled_quadratic (z:=z) (d:=b-x) (abs_le.mpr ⟨by linarith [hx.2,hb.1],
    by linarith [hx.1,hb.2]⟩)
  have he : scaledLoss z (z^2) (z^3) (z^4) (z^5) x b =
      n (z*b)-n z*(b-x)^2+(1-n (z*b))*(z*(3*x-(9/5)*x^2)) := by
    unfold scaledLoss n; ring
  change -(81/64)*scaledLoss z (z^2) (z^3) (z^4) (z^5) x b ≤ _
  rw [he,hBr,h₁.2.2,h₂.2.2,k_eq_n,k_eq_n,
    show 3*(r*b-r*x) = z*(b-x) by dsimp [z];ring,show 3*(r*b)=z*b by dsimp [z];ring]
  linarith only [hm,hn]

theorem momentFloor_le_physical (w : ℝ → ℝ) {r t A B : ℝ} (hr : 0 < r) (hR : r < 1/3)
    (ht : t ∈ Ioc 0 1) (ha : A ∈ Icc 0 1) (hb : B ∈ Icc 0 1) :
    let z := 3*r
    momentFloor z (z^2) (z^3) (z^4) (z^5) t A B ≤
      physicalBlockDeficit w (1-r*(t*A),1-r*(t*(1-A))) (1-r*B,1-r*(1-B)) := by
  dsimp only
  let U := t*A
  let V := t*(1-A)
  have hA' : 1-A ∈ Icc 0 1 := ⟨by linarith [ha.2],by linarith [ha.1]⟩
  have hB' : 1-B ∈ Icc 0 1 := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have mk {a : ℝ} (ha : a ∈ Icc 0 1) : t*a ∈ Icc 0 1 :=
    ⟨mul_nonneg ht.1.le ha.1,by nlinarith only [mul_le_mul ht.2 ha.2 ha.1 (by norm_num : (0:ℝ) ≤ 1)]⟩
  have hUV : r*U+r*V = r*t := by dsimp [U,V]; ring
  have hBB : r*B+r*(1-B) = r := by ring
  have hs := mul_pos hr ht.1
  have hsr : r*t ≤ r := by simpa using mul_le_mul_of_nonneg_left ht.2 hr.le
  have h₁ := pure_loss_lower hs hsr hR.le (mk ha) hb
    (show r*(t*A) ≤ r*t by nlinarith only [mul_nonneg hs.le hA'.1])
  have h₂ := pure_loss_lower hs hsr hR.le (mk hA') hB'
    (show r*(t*(1-A)) ≤ r*t by nlinarith only [mul_nonneg hs.le ha.1])
  dsimp only at h₁ h₂
  have hfield := physicalBlockDeficit_eq (u:=r*U) (v:=r*V) (a:=r*B) (b:=r*(1-B)) w
    (by rw [hUV]; exact hs) (by rw [hBB]; exact hr) (by rw [hBB]; exact hR)
  rw [hfield]
  have hD : divergenceTerm t (2*A-1) (2*B-1) =
      (3/7)*U*correctionL U V B + (3/7)*V*correctionL V U (1-B) := by
    dsimp [divergenceTerm,correctionL,U,V]; ring
  have hG : correctionTerm t (2*A-1) (2*B-1) =
      correctionG U V B+correctionG V U (1-B) := by
    dsimp [correctionTerm,correctionG,topQ,topY,U,V]; ring
  have cancel (x : ℝ) : (r*x)/r=x := by field_simp
  simp only [blockRowSlope, hUV,hBB,show r*V+r*U=r*t by linarith only [hUV],
    show r*(1-B)+r*B=r by ring,cancel,momentFloor,hD,hG,correctionWeight]
  change -(81/64)*scaledLoss _ _ _ _ _ U B ≤
    outerKappa (r*B-r*U)-outerKappa (r*B)*topTailDerivative (r*t) (r*U) at h₁
  change -(81/64)*scaledLoss _ _ _ _ _ V (1-B) ≤
    outerKappa (r*(1-B)-r*V)-outerKappa (r*(1-B))*topTailDerivative (r*t) (r*V) at h₂
  dsimp only [U,V] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- In physical coordinates the scaled level ratio and both coordinate
shares lie in the unit interval, including on all rectangle edges. -/
theorem physical_block_lower_of_floor
    (hf : ∀ {z t A B : ℝ}, z ∈ Icc 0 1 → t ∈ Icc 0 1 → A ∈ Icc 0 1 → B ∈ Icc 0 1 →
      1/152 ≤ momentFloor z (z^2) (z^3) (z^4) (z^5) t A B)
    (w : ℝ → ℝ) (h l : ℝ × ℝ) (hh₁ : h.1 ≤ 1) (hh₂ : h.2 ≤ 1)
    (hl₁ : l.1 ≤ 1) (hl₂ : l.2 ≤ 1) (hs : sumValue h < 2)
    (hlose : sumValue l ≤ sumValue h) (hR : rho l < 1/3) :
    1/152 ≤ physicalBlockDeficit w h l := by
  let s := 2-sumValue h
  let r := rho l
  let t := s/r
  let A := (1-h.1)/s
  let B := (1-l.1)/r
  have hs' : 0 < s := sub_pos.mpr hs
  have hsr : s ≤ r := by dsimp [s,r,rho]; linarith
  have hr' := hs'.trans_le hsr
  have hA : A ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hh₁) hs'.le,(div_le_one hs').mpr (by dsimp [s,sumValue];linarith)⟩
  have hB : B ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl₁) hr'.le,(div_le_one hr').mpr (by dsimp [r,rho,sumValue];linarith)⟩
  have ht : t ∈ Ioc 0 1 := ⟨div_pos hs' hr',(div_le_one hr').mpr hsr⟩
  have hz : 3*r ∈ Icc 0 1 := ⟨by linarith,by dsimp [r]; linarith⟩
  have hh := (hf hz ⟨ht.1.le,ht.2⟩ hA hB).trans (momentFloor_le_physical w hr' hR ht hA hB)
  have h₁ : r*(t*A) = 1-h.1 := by dsimp only [t,A]; field_simp [hr'.ne',hs'.ne']
  have h₂ : r*(t*(1-A)) = 1-h.2 := by
    have hsum : r*t = s := by dsimp only [t]; field_simp
    dsimp [s,sumValue] at hsum
    linarith only [h₁,hsum]
  have l₁ : r*B = 1-l.1 := by dsimp only [B]; field_simp
  have l₂ : r*(1-B) = 1-l.2 := by
    have he : r = 2-(l.1+l.2) := rfl
    linarith only [l₁,he]
  simpa only [h₁,h₂,l₁,l₂,sub_sub_cancel,Prod.mk.eta] using hh

end
end
end ShiftedAuction.Rows
