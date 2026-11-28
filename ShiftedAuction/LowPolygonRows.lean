import ShiftedAuction.PhysicalRows
import ShiftedAuction.LowRows
import Mathlib.Tactic

/-! Every low-winner row is a tie-ended segment. The explicit differentiable
blend is a primitive for its density, for both choices of the reserve. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory OuterField Filter Topology

theorem low_physical_row (w : ℝ → ℝ) {s p t dw : ℝ}
    (hs : 0 < s) (hS : s < 1/3) (hp : p ∈ Icc 0 s) (ht : t ∈ Icc 0 s)
    (hW : HasDerivAt (activeWeight w) dw s) (hSigns : LowSigns s (activeWeight w s) dw) :
    let R := physicalRows w (p,s-p)
    0 ≤ R.stop t ∧ 0 ≤ R.edge t ∧ 0 ≤ R.mass t ∧
      IntervalIntegrable (R.density t) volume 0 (R.stop t) ∧
      0 ≤ᵐ[volume.restrict (Ioc 0 (R.stop t))] R.density t := by
  let h : ℝ × ℝ := (p,s-p)
  let r := s-t
  let a := activeWeight w s
  let d := fun x => 3/2+a*stripDensity s p x+dw*stripWeightDerivative s p x
  let F := fun x => lowFirst s p x t a dw
  have hr : 0 ≤ r := sub_nonneg.mpr ht.2
  have hrs : r ≤ s := sub_le_self _ ht.1
  have hi := (bandPrimitive_pos_small hs hS.le).ne'
  have he : (physicalRows w h).stop t = r := by
    change min (min 1 (p+1/3)) (p+(s-p)-t) = s-t
    rw [add_sub_cancel]
    exact min_eq_right (le_min (by linarith) (by linarith [hp.1]))
  have he0 : (physicalRows w h).edge t = 0 := by
    simp only [physicalRows,fieldRows,h,add_sub_cancel,edgeCharge,
      ite_eq_right (show ¬(1≤p+1/3 ∧ 1≤s-t) by intro H; linarith [H.2,ht.1])]
  have hF (x : ℝ) (hx : x ∈ Icc 0 s) : (field w h (x,t)).1 = F x :=
    low_field_first w hs hS hp hx ht hW
  have hDer (x : ℝ) : HasDerivAt F (-(a*stripDensity s p x+dw*stripWeightDerivative s p x)) x := by
    exact ((((hasDerivAt_blendLevel_loser hi p x a dw).const_sub (3*p/2-1/2)).add_const
      (blendLevel s (s-p) t a dw)).add_const (blendPosition s (s-p) t a))
  have hd (x : ℝ) (hx : x ∈ Ioo 0 r) : physicalRowDensity w h (x,t) = d x := by
    have hfield : (fun u => (field w h (u,t)).1) =ᶠ[𝓝 x] F := by
      filter_upwards [lt_mem_nhds hx.1,gt_mem_nhds (hx.2.trans_le hrs)] with u hlo hhi
      exact hF u ⟨hlo.le,hhi.le⟩
    rw [physicalRowDensity,if_neg (by dsimp [rho,sumValue]; dsimp [r] at hx; linarith [hx.2])]
    rw [((hDer x).congr_of_eventuallyEq hfield).deriv]
    dsimp [d]; ring
  have hiD : IntervalIntegrable d volume 0 r := (continuous_lowRowDensity s p a dw).intervalIntegrable ..
  have hM := actual_low_row_mass w hs hS hp (show r∈Icc 0 s from ⟨hr,hrs⟩) hW
  rw [show s-r=t by dsimp [r]; ring] at hM
  change (0 ≤ (physicalRows w h).stop t) ∧ (0 ≤ (physicalRows w h).edge t) ∧
    0 ≤ rowMass ((physicalRows w h).stop t) ((field w h (0,t)).1)
      ((physicalRows w h).edge t) (fun x => physicalRowDensity w h (x,t)) ∧
    IntervalIntegrable (fun x => physicalRowDensity w h (x,t)) volume 0 ((physicalRows w h).stop t) ∧ _
  rw [he,he0]
  refine ⟨hr,le_rfl,?_,hiD.congr_uIoo (by rw [uIoo_of_le hr]; exact fun x hx => (hd x hx).symm),?_⟩
  · unfold rowMass at hM ⊢
    rw [intervalIntegral.integral_congr_Ioo_of_le hr hd]
    exact (hSigns.tie p r hp ⟨hr,hrs⟩).trans_eq hM.symm
  · change (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 r)] (fun x => physicalRowDensity w h (x,t))
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (s:=Ioc 0 r) (Measure.ae_ne (volume : Measure ℝ) r)] with x hx hne
    rw [hd x ⟨hx.1,lt_of_le_of_ne hx.2 hne⟩]
    exact hSigns.row p x hp ⟨hx.1.le,hx.2.trans hrs⟩

end
end ShiftedAuction.Rows
