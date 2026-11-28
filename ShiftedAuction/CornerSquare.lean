import ShiftedAuction.CornerPartition
import ShiftedAuction.ConvexSlice
import Mathlib.Tactic

/-! # Lebesgue decomposition of the square by two low levels -/
namespace ShiftedAuction.Boundary
noncomputable section
open MeasureTheory Set

def bidSquare : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
def aboveLevel (s : ℝ) := bidSquare ∩ {q : ℝ × ℝ | s < q.1+q.2}

theorem bid_integral_square (f : ℝ × ℝ → ℝ) :
    (∫ y : Bid, f (bidPoint y)) = ∫ q in bidSquare, f q := by
  have hp := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have he := unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  have H := hp.integral_comp he f
  rw [Measure.prod_restrict] at H
  exact H

theorem bidSquare_split_levels {e Z : ℝ} (he : 0 ≤ e) (heZ : e ≤ Z) (hZ : Z ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f bidSquare) :
    (∫ q in bidSquare, f q) =
      (∫ q in levelCell 0 e (fun _ => 0) id, f q) +
      (∫ q in levelCell e Z (fun _ => 0) id, f q) + ∫ q in aboveLevel Z, f q := by
  let T := levelCell 0 e (fun _ => 0) id
  let W := levelCell e Z (fun _ => 0) id
  let O := aboveLevel Z
  have toQ {a b : ℝ} (hb : b ≤ 1) : levelCell a b (fun _ => 0) id ⊆ bidSquare := by
    have h := levelCell_subset_square (a := a) (b := b) (lo := fun _ => 0) (hi := id)
      (fun _ _ => ⟨le_rfl,le_rfl⟩)
    exact h.trans <| Set.prod_mono (Icc_subset_Icc le_rfl hb) (Icc_subset_Icc le_rfl hb)
  have hTQ : T ⊆ bidSquare := toQ (heZ.trans hZ)
  have hWQ : W ⊆ bidSquare := toQ hZ
  have hOQ : O ⊆ bidSquare := inter_subset_left
  have cover : bidSquare =ᵐ[volume] (T ∪ W) ∪ O := by
    filter_upwards [ae_off_level_graph (f := fun _ => (0:ℝ)) measurable_const] with q hx
    apply propext
    constructor
    · intro hq
      have hpos : 0 < q.1 := lt_of_le_of_ne hq.1.1 (Ne.symm hx)
      by_cases hs : Z < q.1+q.2
      · exact Or.inr ⟨hq, hs⟩
      apply Or.inl
      by_cases hse : e < q.1+q.2
      · exact Or.inr ⟨⟨hse,le_of_not_gt hs⟩, hpos, by change q.1 ≤ q.1+q.2; linarith [hq.2.1]⟩
      · exact Or.inl ⟨⟨by linarith [hq.2.1],le_of_not_gt hse⟩, hpos,
          by change q.1 ≤ q.1+q.2; linarith [hq.2.1]⟩
    · rintro ((hq | hq) | hq)
      · exact hTQ hq
      · exact hWQ hq
      · exact hOQ hq
  have hTW : Disjoint T W := disjoint_left.mpr (fun _ hT hW => (not_lt.mpr hT.1.2) hW.1.1)
  have hO : Disjoint (T ∪ W) O := by
    apply disjoint_left.mpr
    rintro q (hT | hW) ho
    · exact (not_lt.mpr (hT.1.2.trans heZ)) ho.2
    · exact (not_lt.mpr hW.1.2) ho.2
  have mW : MeasurableSet W := measurableSet_levelCell measurable_const measurable_id
  have mO : MeasurableSet O := (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  rw [setIntegral_congr_set cover,
    setIntegral_union hO mO ((hf.mono_set hTQ).union (hf.mono_set hWQ)) (hf.mono_set hOQ),
    setIntegral_union hTW mW (hf.mono_set hTQ) (hf.mono_set hWQ)]

end
end ShiftedAuction.Boundary
