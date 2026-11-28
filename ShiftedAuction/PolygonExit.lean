import ShiftedAuction.PolygonPairing
import Mathlib.Tactic

/-! Exit integrals on active faces, ties, and physical square edges. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory

def exitRow (h : ℝ × ℝ) (S : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) :=
  let R := fieldRows h S (fun _ => 0)
  ∫ t in (0:ℝ)..R.top, ((S (R.stop t,t)).1-R.edge t)*φ (R.stop t,t)

def polygonExit (h : ℝ × ℝ) (S : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) :=
  φ (0,0)+exitRow h S φ+exitRow h.swap (transposedField S) (fun q => φ q.swap)

theorem exit_coefficient_square {h s t : ℝ} {S : ℝ → ℝ} (h₁ : 1 ≤ h+1/3) (h₂ : 1 ≤ s-t) :
    S (rowEnd h s t)-edgeCharge h s t S = 1 := by
  rw [rowEnd,min_eq_left h₁,min_eq_left h₂,edgeCharge,if_pos ⟨h₁,h₂⟩]
  ring

theorem exit_coefficient_interior {h s t : ℝ} {S : ℝ → ℝ} (hn : ¬ (1 ≤ h+1/3 ∧ 1 ≤ s-t)) :
    S (rowEnd h s t)-edgeCharge h s t S = S (rowEnd h s t) := by
  rw [edgeCharge,if_neg hn,sub_zero]

theorem exitRow_three_ends (h : ℝ × ℝ) (S : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) :
    exitRow h S φ =
      ∫ t in (0:ℝ)..min (min 1 (h.2+1/3)) (h.1+h.2),
        if 1 ≤ h.1+1/3 ∧ 1 ≤ h.1+h.2-t then φ (1,t)
        else if h.1+1/3 ≤ h.1+h.2-t then (S (h.1+1/3,t)).1*φ (h.1+1/3,t)
        else (S (h.1+h.2-t,t)).1*φ (h.1+h.2-t,t) := by
  apply intervalIntegral.integral_congr
  intro t _
  change ((S (rowEnd h.1 (h.1+h.2) t,t)).1-edgeCharge h.1 (h.1+h.2) t (fun x => (S (x,t)).1))*
    φ (rowEnd h.1 (h.1+h.2) t,t)=
      if 1 ≤ h.1+1/3 ∧ 1 ≤ h.1+h.2-t then φ (1,t)
      else if h.1+1/3 ≤ h.1+h.2-t then (S (h.1+1/3,t)).1*φ (h.1+1/3,t)
      else (S (h.1+h.2-t,t)).1*φ (h.1+h.2-t,t)
  by_cases hR : 1 ≤ h.1+1/3 ∧ 1 ≤ h.1+h.2-t
  · rw [if_pos hR,exit_coefficient_square (S:=fun x => (S (x,t)).1) hR.1 hR.2,
      rowEnd,min_eq_left hR.1,min_eq_left hR.2,one_mul]
  · rw [if_neg hR,exit_coefficient_interior (S:=fun x => (S (x,t)).1) hR]
    by_cases hF : h.1+1/3 ≤ h.1+h.2-t
    · have h₁ : h.1+1/3 ≤ 1 := by by_contra! hh; exact hR ⟨hh.le,hh.le.trans hF⟩
      rw [if_pos hF,rowEnd,min_eq_right h₁,min_eq_left hF]
    · have hL : h.1+h.2-t ≤ min 1 (h.1+1/3) := by
        refine le_min ?_ (lt_of_not_ge hF).le
        by_contra! hh
        exact hR ⟨hh.le.trans (lt_of_not_ge hF).le,hh.le⟩
      rw [if_neg hF,rowEnd,min_eq_right hL]

end
end ShiftedAuction.Rows
