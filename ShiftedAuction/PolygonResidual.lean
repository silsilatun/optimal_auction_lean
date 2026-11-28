import ShiftedAuction.PolygonPairing
import ShiftedAuction.Cells
import Mathlib.Tactic

/-! The functional of the row and column decomposition is the signed losing
measure on physical coordinates. Its support includes both coordinate axes. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory

def losingPolygon (h : ℝ × ℝ) :=
  polygon (min 1 (h.1+1/3)) (min 1 (h.2+1/3)) (h.1+h.2)

def closedPolygon (h : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 (min 1 (h.1+1/3)) ∧ q.2 ∈ Icc 0 (min 1 (h.2+1/3)) ∧
    q.1+q.2 ≤ h.1+h.2}

theorem bid_mem_closedPolygon (y z : Bid) :
    bidPoint y ∈ closedPolygon (bidPoint z) ↔ y ∈ Menu.loserPolygon z := by
  simp only [closedPolygon,Menu.loserPolygon,bidPoint,mem_setOf_eq,mem_Icc,le_min_iff,
    y.1.property.1,y.1.property.2,y.2.property.1,y.2.property.2,true_and,Menu.total]
  tauto

theorem row_mem_closedPolygon {h : ℝ × ℝ} {t x : ℝ}
    (ht : t ∈ Icc 0 (min (min 1 (h.2+1/3)) (h.1+h.2)))
    (hx : x ∈ Icc 0 (rowEnd h.1 (h.1+h.2) t)) : (x,t) ∈ closedPolygon h := by
  obtain ⟨hx₀,hx₁,hx₂⟩ := (show 0 ≤ x ∧ x ≤ min 1 (h.1+1/3) ∧ x ≤ h.1+h.2-t by
    simpa only [rowEnd,mem_Icc,le_min_iff] using hx)
  exact ⟨⟨hx₀,hx₁⟩,⟨ht.1,ht.2.trans (min_le_left ..)⟩,by linarith⟩

theorem closedPolygon_swap (h q : ℝ × ℝ) : q.swap ∈ closedPolygon h ↔ q ∈ closedPolygon h.swap := by
  simp only [closedPolygon,mem_setOf_eq,Prod.fst_swap,Prod.snd_swap,add_comm q.2 q.1,add_comm h.2 h.1]
  tauto

private theorem rows_zero_on_closed {h : ℝ × ℝ} {S d φ}
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2) (hz : ∀ q ∈ closedPolygon h, φ q = 0) :
    (∫ t in (0:ℝ)..(fieldRows h S d).top, (fieldRows h S d).test φ t) = 0 := by
  let R := fieldRows h S d
  have htop : 0 ≤ R.top := le_min (le_min zero_le_one (by linarith)) (add_nonneg h₁ h₂)
  calc
    _ = ∫ t in (0:ℝ)..R.top, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le htop] at ht
      have hr : 0 ≤ R.stop t := le_min (le_min zero_le_one (by linarith)) (by
        have hb := ht.2.trans (min_le_right (min 1 (h.2+1/3)) (h.1+h.2))
        linarith)
      have hg (x : ℝ) (hx : x ∈ Icc 0 (R.stop t)) : φ (x,t) = 0 :=
        hz _ (row_mem_closedPolygon ht hx)
      change R.left t*φ (0,t) - R.edge t*φ (R.stop t,t) - (∫ x in (0:ℝ)..R.stop t, R.density t x*φ (x,t)) = 0
      have he : (∫ x in (0:ℝ)..R.stop t, R.density t x*φ (x,t)) =
          ∫ x in (0:ℝ)..R.stop t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hr] at hx
        simp [hg x hx]
      simp [hg 0 ⟨le_rfl,hr⟩,hg _ ⟨hr,le_rfl⟩,he]
    _ = 0 := by simp

theorem losingAction_zero_on_closed {h : ℝ × ℝ} {S dR dC φ}
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2) (hz : ∀ q ∈ closedPolygon h, φ q = 0) :
    losingAction h S dR dC φ = 0 := by
  have hzero : ((0:ℝ),(0:ℝ)) ∈ closedPolygon h :=
    ⟨⟨le_rfl,le_min zero_le_one (by linarith)⟩,⟨le_rfl,le_min zero_le_one (by linarith)⟩,by dsimp; linarith⟩
  have hswap (q : ℝ × ℝ) (hq : q ∈ closedPolygon h.swap) : φ q.swap = 0 :=
    hz _ ((closedPolygon_swap h q).2 hq)
  unfold losingAction rowColumnAction
  rw [hz _ hzero,rows_zero_on_closed h₁ h₂ hz,rows_zero_on_closed (h:=h.swap) h₂ h₁ hswap]
  ring

def FiberFamily.weightedIntegral (R : FiberFamily) (φ : ℝ × ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0:ℝ)..R.stop t, R.density t x*φ (x,t)

def planarLosingAction (h : ℝ × ℝ) (S : ℝ × ℝ → ℝ × ℝ) (dR dC φ : ℝ × ℝ → ℝ) :=
  let R := fieldRows h S dR
  let C := fieldRows h.swap (transposedField S) (transposedDensity dC)
  φ (0,0) + (∫ t in (0:ℝ)..R.top, R.boundary φ t) +
    (∫ t in (0:ℝ)..C.top, C.boundary (fun q => φ q.swap) t) -
    ∫ q in losingPolygon h, (dR q+dC q)*φ q

private theorem integral_test_eq (R : FiberFamily) (φ : ℝ × ℝ → ℝ)
    (hb : IntervalIntegrable (R.boundary φ) volume 0 R.top)
    (hd : IntervalIntegrable (R.weightedIntegral φ) volume 0 R.top) :
    (∫ t in (0:ℝ)..R.top, R.test φ t) =
      (∫ t in (0:ℝ)..R.top, R.boundary φ t) - ∫ t in (0:ℝ)..R.top, R.weightedIntegral φ t :=
  intervalIntegral.integral_sub hb hd

theorem losingAction_eq_planar (h : ℝ × ℝ) (S : ℝ × ℝ → ℝ × ℝ) (dR dC φ : ℝ × ℝ → ℝ)
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2)
    (hbR : IntervalIntegrable ((fieldRows h S dR).boundary φ) volume 0 (fieldRows h S dR).top)
    (hdR : IntervalIntegrable ((fieldRows h S dR).weightedIntegral φ) volume 0 (fieldRows h S dR).top)
    (hbC : let C := fieldRows h.swap (transposedField S) (transposedDensity dC)
      IntervalIntegrable (C.boundary (fun q => φ q.swap)) volume 0 C.top)
    (hdC : let C := fieldRows h.swap (transposedField S) (transposedDensity dC)
      IntervalIntegrable (C.weightedIntegral (fun q => φ q.swap)) volume 0 C.top)
    (hAR : IntegrableOn (fun q => dR q*φ q) (losingPolygon h))
    (hAC : IntegrableOn (fun q => dC q*φ q) (losingPolygon h)) :
    losingAction h S dR dC φ = planarLosingAction h S dR dC φ := by
  have ha : 0 ≤ min 1 (h.1+1/3) := le_min zero_le_one (by linarith)
  have hb : 0 ≤ min 1 (h.2+1/3) := le_min zero_le_one (by linarith)
  have hs := add_nonneg h₁ h₂
  have hIR := integral_polygon_rows ha hb hs hAR
  have hIC := integral_polygon_columns ha hb hs hAC
  unfold losingAction rowColumnAction planarLosingAction
  rw [integral_test_eq _ _ hbR hdR,integral_test_eq _ _ hbC hdC]
  simp only [add_mul,integral_add hAR hAC]
  unfold losingPolygon
  rw [hIR,hIC]
  simp only [fieldRows,FiberFamily.weightedIntegral,
    rowEnd,transposedDensity,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk,add_comm h.2 h.1]
  ring

end
end ShiftedAuction.Rows
