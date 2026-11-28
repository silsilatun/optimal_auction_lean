import ShiftedAuction.PolygonResidual
import ShiftedAuction.BlockRowField
import ShiftedAuction.LowField
import ShiftedAuction.TopFloor
import ShiftedAuction.CornerStreamRegular
import Mathlib.Tactic

/-! Fixed-winner extensions used in the weak Green formula. At the block
interface the correction has the scalar factor max(0,1−3ρ), so the field
itself is locally Lipschitz across that line. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set OuterField Boundary

def HasRowExtension (h : ℝ × ℝ) (S : ℝ × ℝ → ℝ) :=
  ∃ P : ℝ × ℝ → ℝ, LocallyLipschitz P ∧ EqOn S P (closedPolygon h)

private theorem lladd {f g : ℝ × ℝ → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x+g x) :=
  (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1+q.2) by fun_prop).locallyLipschitz.comp (hf.prodMk hg)
private theorem llsub {f g : ℝ × ℝ → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x-g x) :=
  (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1-q.2) by fun_prop).locallyLipschitz.comp (hf.prodMk hg)
private theorem llmul {f g : ℝ × ℝ → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x*g x) :=
  (show ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1*q.2) by fun_prop).locallyLipschitz.comp (hf.prodMk hg)
private theorem stripLevel_lip (s p : ℝ) (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    LocallyLipschitz (fun q => stripLevelDerivative s p (g q)) := by
  let L (q : ℝ × ℝ) := -outerProfile (p-g q)+outerProfile (s-g q)*outerProfile (s-p)/outerPrimitive s -
    outerProfile (g q)*tail s p
  have hP := locallyC11_profile.contDiff
  have hL : ContDiff ℝ 1 L := by dsimp [L]; fun_prop
  have hG : ContDiff ℝ 1 (fun q => s-g q) := contDiff_const.sub hg
  have hu := llsub hL.locallyLipschitz
    (llmul (locallyLipschitz_outerKappa.comp hG.locallyLipschitz) (LocallyLipschitz.const (tail s (s-p))))
  convert hu using 1
  funext q
  dsimp [stripLevelDerivative,L]
  ring

private theorem stripPos_lip (s p : ℝ) (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    LocallyLipschitz (fun q => stripPositionDerivative s p (g q)) := by
  let L (q : ℝ × ℝ) := outerProfile (p-g q) -
    (outerProfile (s-g q)*outerProfile (s-p)+(1-s)*outerProfile (g q)*outerProfile p)/outerPrimitive s
  have hP := locallyC11_profile.contDiff
  have hL : ContDiff ℝ 1 L := by dsimp [L]; fun_prop
  have hG : ContDiff ℝ 1 (fun q => p-g q) := contDiff_const.sub hg
  have hu := lladd hL.locallyLipschitz
    (llmul (LocallyLipschitz.const (1-s+p)) (locallyLipschitz_outerKappa.comp hG.locallyLipschitz))
  convert hu using 1
  funext q
  dsimp [stripPositionDerivative,L]
  ring

private theorem topBase_lip (h : ℝ × ℝ) : LocallyLipschitz (topBaseEntry h) := by
  let L (q : ℝ × ℝ) := 3*h.1/2-1/2 + outerProfile (h.1-q.1) -
    outerProfile (1-q.1)*topTailDerivative (2-sumValue h) (1-h.1) +
    outerProfile (1-q.2)*(topTailDerivative (2-sumValue h) (1-h.2)-
      (2-sumValue h)*outerProfile (1-h.2)/outerPrimitive (2-sumValue h))
  have hP := locallyC11_profile.contDiff
  have hL : ContDiff ℝ 1 L := by dsimp [L]; fun_prop
  have hG : ContDiff ℝ 1 (fun q : ℝ × ℝ => h.2-q.2) := contDiff_const.sub contDiff_snd
  have hu := lladd hL.locallyLipschitz
    (llmul (LocallyLipschitz.const (1-h.1)) (locallyLipschitz_outerKappa.comp hG.locallyLipschitz))
  convert hu using 1
  funext q
  dsimp [topBaseEntry,L]
  ring

theorem regular_field_extension (w : ℝ → ℝ) {h : ℝ × ℝ}
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2)
    (hs : 0 < sumValue h) (hS : sumValue h < 2) (hK : sumValue h ≠ 1)
    (hw : sumValue h < 1/3 → ∃ dw, HasDerivAt (activeWeight w) dw (sumValue h)) :
    HasRowExtension h (fun q => (field w h q).1) := by
  let s := sumValue h
  let p := h.1
  have hp : p ∈ Icc 0 s := ⟨h₁,by dsimp [s,p,sumValue]; linarith⟩
  have he : (p,s-p) = h := by rcases h with ⟨x,y⟩; change (x,x+y-x)=(x,y); congr 1; ring
  have hP := locallyC11_profile.contDiff
  rcases lt_or_ge s (1/3) with hlo | hlo
  · obtain ⟨dw,hD⟩ := hw hlo
    let F (q : ℝ × ℝ) := lowFirst s p q.1 q.2 (activeWeight w s) dw
    have hF : ContDiff ℝ 1 F := by
      dsimp [F,lowFirst,blendLevel,blendPosition,lowLevel,lowPosition,stripMember,
        bandProfile,bandSlopeMagnitude,bandTail]
      fun_prop
    refine ⟨F,hF.locallyLipschitz,?_⟩
    intro q hq
    obtain ⟨hq₁,hq₂,hL⟩ := hq
    change q.1+q.2 ≤ s at hL
    have H := low_field_first w hs hlo hp (show q.1 ∈ Icc 0 s from ⟨hq₁.1,by linarith [hq₂.1]⟩)
      (show q.2 ∈ Icc 0 s from ⟨hq₂.1,by linarith [hq₁.1]⟩) hD
    rwa [he,Prod.mk.eta] at H
  rcases lt_or_gt_of_ne hK with hmid | hhigh
  · let F (q : ℝ × ℝ) := 3*h.1/2-1/2-stripLevelDerivative s h.1 q.1 +
      stripLevelDerivative s h.2 q.2+stripPositionDerivative s h.2 q.2
    refine ⟨F,?_,?_⟩
    · exact lladd (lladd (llsub (LocallyLipschitz.const (3*h.1/2-1/2))
        (stripLevel_lip s h.1 Prod.fst contDiff_fst)) (stripLevel_lip s h.2 Prod.snd contDiff_snd))
        (stripPos_lip s h.2 Prod.snd contDiff_snd)
    · intro q hq
      have hL : q.1+q.2 ≤ h.1+h.2 := hq.2.2
      exact middle_field_first w hlo hmid (by change 1/3 ≤ 2-(q.1+q.2); dsimp [sumValue] at hmid; linarith)
  · let R (q : ℝ × ℝ) := positiveLevel (2-s) (rho q)
    let G (q : ℝ × ℝ) := (1+rho q)*(rho q)*correctionG ((1-h.1)/R q) ((1-h.2)/R q) ((1-q.1)/R q)
    let A (q : ℝ × ℝ) := max 0 (1-3*rho q)
    have hB := topBase_lip h
    have hA : LocallyLipschitz A := (LocallyLipschitz.const (0:ℝ)).max
      (show ContDiff ℝ 1 (fun q : ℝ × ℝ => 1-3*rho q) by dsimp [rho,sumValue]; fun_prop).locallyLipschitz
    have hρ : ContDiff ℝ 1 rho := by unfold rho sumValue; fun_prop
    have hR : ContDiff ℝ 1 R := ((contDiff_positiveLevel _).of_le (by norm_num)).comp hρ
    have hR' (q : ℝ × ℝ) : R q ≠ 0 := (positiveLevel_pos (sub_pos.mpr hS) _).ne'
    have hG : ContDiff ℝ 1 G := by
      dsimp [G,correctionG,topQ,topY,rho,sumValue]
      fun_prop (disch := exact hR' _)
    refine ⟨fun q => topBaseEntry h q+A q*G q,lladd hB (llmul hA hG.locallyLipschitz),?_⟩
    intro q hq
    change (field w h q).1 = topBaseEntry h q + A q*G q
    have hh : sumValue q ≤ s := hq.2.2
    have heR : R q = rho q := positiveLevel_eq (sub_pos.mpr hS) (by dsimp [rho]; linarith)
    by_cases hc : rho q < 1/3
    · rw [field_block_first w hS (by dsimp [rho]; linarith) hc]
      simp only [topBaseEntry,A,G,heR,correctionWeight,max_eq_right (show 0≤1-3*rho q by linarith)]
      ring
    · rw [top_field_first w hhigh hS (le_of_not_gt hc)]
      simp only [topBaseEntry,A,max_eq_left (show 1-3*rho q≤0 by linarith),zero_mul,add_zero]

end
end ShiftedAuction.Rows
