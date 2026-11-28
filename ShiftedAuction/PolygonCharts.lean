import ShiftedAuction.PolygonIntegrals
import Mathlib.Tactic

/-! Two continuous formulas separated by a measurable cut represent the
field trace and the area density on a regular loser polygon. Finite area and
edge variation then follow from compactness. -/
namespace ShiftedAuction.Rows
noncomputable section
open Set MeasureTheory

structure PieceChart (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  cut : Set X
  measurable : MeasurableSet cut
  first : X → ℝ
  second : X → ℝ
  first_cont : Continuous first
  second_cont : Continuous second

def PieceChart.eval {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (C : PieceChart X) (x : X) : ℝ := by
  classical
  exact C.cut.piecewise C.first C.second x

def PieceChart.one {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (f : X → ℝ)
    (hc : Continuous f) : PieceChart X := ⟨univ,MeasurableSet.univ,f,f,hc,hc⟩

theorem PieceChart.eval_one {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (f : X → ℝ)
    (hc : Continuous f) (x : X) : (PieceChart.one f hc).eval x = f x := by
  classical
  unfold PieceChart.eval PieceChart.one Set.piecewise
  split <;> rfl

theorem PieceChart.eval_mem {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (C : PieceChart X) {x : X} (h : x ∈ C.cut) : C.eval x = C.first x := by
  simp only [PieceChart.eval,Set.piecewise,ite_eq_left h]

theorem PieceChart.eval_notMem {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (C : PieceChart X) {x : X} (h : x ∉ C.cut) : C.eval x = C.second x := by
  simp only [PieceChart.eval,Set.piecewise,ite_eq_right h]

private theorem chart_integrable_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (C : PieceChart X) {K : Set X} (hK : IsCompact K) : IntegrableOn C.eval K μ := by
  classical
  apply Integrable.piecewise C.measurable.nullMeasurableSet
    ((C.first_cont.continuousOn.integrableOn_compact hK).integrableOn)
    ((C.second_cont.continuousOn.integrableOn_compact hK).integrableOn)

private theorem chart_integrable_line (C : PieceChart (ℝ × ℝ)) (p : ℝ → ℝ × ℝ)
    (hp : Continuous p) (T : ℝ) : IntervalIntegrable (fun t => C.eval (p t)) volume 0 T := by
  classical
  let C' : PieceChart ℝ := ⟨p ⁻¹' C.cut,hp.measurable C.measurable,
    C.first ∘ p,C.second ∘ p,C.first_cont.comp hp,C.second_cont.comp hp⟩
  have hI := chart_integrable_compact (μ:=volume) C' (K:=uIcc 0 T) isCompact_uIcc
  exact hI.intervalIntegrable

def ChartData (h : ℝ × ℝ) (S d : ℝ × ℝ → ℝ) : Prop :=
  ∃ F D : PieceChart (ℝ × ℝ),
    EqOn S F.eval (closedPolygon h) ∧ d =ᵐ[volume.restrict (losingPolygon h)] D.eval

theorem chart_integrabilities {h : ℝ × ℝ} {S : ℝ × ℝ → ℝ × ℝ} {d : ℝ × ℝ → ℝ}
    (h₁ : 0 ≤ h.1) (h₂ : 0 ≤ h.2) (data : ChartData h (fun q => (S q).1) d) :
    let R := fieldRows h S d
    IntegrableOn d (losingPolygon h) ∧ IntervalIntegrable R.left volume 0 R.top ∧
      IntervalIntegrable R.edge volume 0 R.top := by
  classical
  obtain ⟨F,D,hF,hD⟩ := data
  let R := fieldRows h S d
  have htop : 0 ≤ R.top := le_min (le_min zero_le_one (by linarith)) (add_nonneg h₁ h₂)
  have hstop (t : ℝ) (ht : t ∈ Icc 0 R.top) : 0 ≤ R.stop t :=
    le_min (le_min zero_le_one (by linarith)) (sub_nonneg.mpr (ht.2.trans (min_le_right ..)))
  refine ⟨?_,?_,?_⟩
  · have hsub : losingPolygon h ⊆ Icc ((0:ℝ),(0:ℝ)) (1,1) := by
      rintro ⟨x,t⟩ hx
      obtain ⟨hx,hx',ht,ht',_⟩ := polygon_mem.mp hx
      exact ⟨⟨hx.le,ht.le⟩,⟨hx'.trans (min_le_left ..),ht'.trans (min_le_left ..)⟩⟩
    exact ((chart_integrable_compact D isCompact_Icc).mono_set hsub).congr_fun_ae hD.symm
  · apply (chart_integrable_line F (fun t => (0,t)) (continuous_const.prodMk continuous_id) R.top).congr_uIoo
    rw [uIoo_of_le htop]; intro t ht
    exact (hF (row_mem_closedPolygon ⟨ht.1.le,ht.2.le⟩ ⟨le_rfl,hstop t ⟨ht.1.le,ht.2.le⟩⟩)).symm
  · let edgeSet := {t : ℝ | 1 ≤ h.1+1/3 ∧ 1 ≤ h.1+h.2-t}
    have hset : MeasurableSet edgeSet := (MeasurableSet.const _).inter (measurableSet_le measurable_const
      (measurable_const.sub measurable_id))
    have hI := (chart_integrable_line F (fun t => (1,t)) (continuous_const.prodMk continuous_id) R.top).sub
      (intervalIntegrable_const (c:=(1:ℝ)))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htop] at hI ⊢
    apply (hI.indicator hset).congr_fun _ measurableSet_Ioc
    intro t ht
    change edgeSet.indicator (fun t => F.eval (1,t)-1) t =
      edgeCharge h.1 (h.1+h.2) t (fun x => (S (x,t)).1)
    by_cases hj : t ∈ edgeSet
    · have hj' : 1 ≤ h.1+1/3 ∧ 1 ≤ h.1+h.2-t := hj
      rw [indicator_of_mem hj,edgeCharge,if_pos hj']
      have he : R.stop t = 1 := by
        change rowEnd h.1 (h.1+h.2) t = 1
        rw [rowEnd,min_eq_left hj.1,min_eq_left hj.2]
      have hp := row_mem_closedPolygon (h:=h) ⟨ht.1.le,ht.2⟩
        (show 1 ∈ Icc 0 (R.stop t) by rw [he]; exact ⟨zero_le_one,le_rfl⟩)
      rw [← hF hp]
    · have hj' : ¬ (1 ≤ h.1+1/3 ∧ 1 ≤ h.1+h.2-t) := hj
      rw [indicator_of_notMem hj,edgeCharge,if_neg hj']

end
end ShiftedAuction.Rows
