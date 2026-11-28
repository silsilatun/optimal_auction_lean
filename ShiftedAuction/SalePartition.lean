import ShiftedAuction.OuterEdges
import ShiftedAuction.CornerSquare

noncomputable section
namespace ShiftedAuction.Menu
open MeasureTheory Set Boundary Sale

def saleCell (z : Bid) : Sale → Set (ℝ × ℝ)
  | bundle₁ => winningCell z
  | bundle₂ => losingCell z
  | split₁₂ => Ioc (faceUpper z.1) 1 ×ˢ Ioc 0 (faceLower z.2)
  | split₂₁ => Ioc 0 (faceLower z.1) ×ˢ Ioc (faceUpper z.2) 1

theorem measurable_saleCell (z : Bid) (a : Sale) : MeasurableSet (saleCell z a) := by
  cases a with
  | bundle₁ =>
    exact measurableSet_levelCell (lo := winnerLower z) (hi := winnerUpper z)
      (by unfold winnerLower; fun_prop) (by unfold winnerUpper; fun_prop)
  | bundle₂ => exact Rows.measurableSet_polygon .. 
  | split₁₂ | split₂₁ => exact measurableSet_Ioc.prod measurableSet_Ioc

theorem saleCell_subset (z : Bid) (a : Sale) : saleCell z a ⊆ bidSquare := by
  have za := face_intervals z.1.property z.2.property
  have zb := face_intervals z.2.property z.1.property
  intro q h
  cases a with
  | bundle₁ =>
    obtain ⟨_,hx,hy⟩ := h
    change max (max 0 _) (q.1+q.2-1) < q.1 at hx
    change q.1 ≤ min 1 (q.1+q.2-max 0 _) at hy
    rw [max_lt_iff,max_lt_iff] at hx
    rw [le_min_iff] at hy
    exact ⟨⟨hx.1.1.le,hy.1⟩,⟨by linarith [hy.2,le_max_left 0 ((z.2:ℝ)-1/3)],by linarith [hx.2]⟩⟩
  | bundle₂ =>
    obtain ⟨hx,hx',hy,hy',_⟩ := Rows.polygon_mem.mp h
    exact ⟨⟨hx.le,hx'.trans (min_le_left ..)⟩,⟨hy.le,hy'.trans (min_le_left ..)⟩⟩
  | split₁₂ => exact ⟨⟨za.2.1.1.trans h.1.1.le,h.1.2⟩,⟨h.2.1.le,h.2.2.trans zb.1.2⟩⟩
  | split₂₁ => exact ⟨⟨h.1.1.le,h.1.2.trans za.1.2⟩,⟨zb.2.1.1.trans h.2.1.le,h.2.2⟩⟩

private theorem ae_coordinate_off (t : ℝ) : ∀ᵐ x : Coordinate, (x:ℝ) ≠ t := by
  by_cases h : t ∈ Icc (0:ℝ) 1
  · filter_upwards [Measure.ae_ne (volume : Measure Coordinate) (⟨t,h⟩ : Coordinate)] with x hx
    exact fun e => hx (Subtype.ext e)
  · exact .of_forall fun x he => h (he ▸ x.property)

theorem ae_sale_cells (z : Bid) :
    ∀ᵐ p : Bid, ∀ a : Sale, soldWinner (p,z) = a ↔ bidPoint p ∈ saleCell z a := by
  have fst (t : ℝ) : ∀ᵐ y : Bid, (y.1:ℝ) ≠ t :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Coordinate)) (ν := volume)).tendsto_ae (ae_coordinate_off t)
  have snd (t : ℝ) : ∀ᵐ y : Bid, (y.2:ℝ) ≠ t :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Coordinate)) (ν := volume)).tendsto_ae (ae_coordinate_off t)
  have upper {a b : ℝ} (ha : a ≤ 1) : faceUpper b < a ↔ b+1/3 < a := by
    simp only [faceUpper,min_lt_iff,not_lt.mpr ha,false_or]
  have lower {a b : ℝ} (ha : 0 ≤ a) (hn : a ≠ 0) (hb : a ≠ b-1/3) :
      (0 < a ∧ a ≤ faceLower b) ↔ a+1/3 < b := by
    have h₀ := lt_of_le_of_ne ha (Ne.symm hn)
    simp only [faceLower,le_max_iff,not_le.mpr h₀,false_or,h₀,true_and]
    constructor
    · intro h; linarith [lt_of_le_of_ne h hb]
    · intro h; linarith
  filter_upwards [physical_bundle_cells z,fst 0,snd 0,fst ((z.1:ℝ)-1/3),snd ((z.2:ℝ)-1/3)] with y hh x₀ y₀ hx hy a
  cases a with
  | bundle₁ => exact hh.1
  | bundle₂ => exact hh.2
  | split₁₂ =>
    rw [soldWinner_split₁₂_iff]
    change _ ↔ (faceUpper z.1 < (y.1:ℝ) ∧ (y.1:ℝ) ≤ 1) ∧ 0 < (y.2:ℝ) ∧ (y.2:ℝ) ≤ faceLower z.2
    rw [upper y.1.property.2,lower y.2.property.1 y₀ hy]
    simp [y.1.property.2]
  | split₂₁ =>
    rw [soldWinner_split₂₁_iff]
    change _ ↔ (0 < (y.1:ℝ) ∧ (y.1:ℝ) ≤ faceLower z.1) ∧ faceUpper z.2 < (y.2:ℝ) ∧ (y.2:ℝ) ≤ 1
    rw [upper y.2.property.2,lower y.1.property.1 x₀ hx]
    simp [y.2.property.2]

theorem integral_sale_partition (z : Bid) (f : Sale → ℝ × ℝ → ℝ)
    (hi : ∀ a, IntegrableOn (f a) (saleCell z a)) :
    (∫ y : Bid, f (soldWinner (y,z)) (bidPoint y)) =
      (∫ q in saleCell z bundle₁,f bundle₁ q) + (∫ q in saleCell z bundle₂,f bundle₂ q) +
      (∫ q in saleCell z split₁₂,f split₁₂ q) + ∫ q in saleCell z split₂₁,f split₂₁ q := by
  classical
  let F := fun a => (saleCell z a).indicator (f a)
  have iF (a : Sale) : Integrable (F a) volume := (integrable_indicator_iff (measurable_saleCell z a)).mpr (hi a)
  have h (a : Sale) : (∫ q in bidSquare,F a q) = ∫ q in saleCell z a,f a q := by
    rw [show (∫ q in bidSquare,F a q) = ∫ q in bidSquare ∩ saleCell z a,f a q from
      setIntegral_indicator (measurable_saleCell z a)]
    rw [inter_eq_right.mpr (saleCell_subset z a)]
  let g := fun q => F bundle₁ q + F bundle₂ q + F split₁₂ q + F split₂₁ q
  have eqn : (∫ y : Bid,f (soldWinner (y,z)) (bidPoint y)) = ∫ y : Bid,g (bidPoint y) := by
    apply integral_congr_ae
    filter_upwards [ae_sale_cells z] with y hy
    simp only [g,F,Set.indicator_apply,← hy]
    cases soldWinner (y,z) <;> simp
  rw [eqn,bid_integral_square]
  have j (a : Sale) : IntegrableOn (F a) bidSquare := (iF a).integrableOn
  change (∫ q in bidSquare, (F bundle₁ + F bundle₂ + F split₁₂ + F split₂₁) q) = _
  rw [integral_add' (((j bundle₁).add (j bundle₂)).add (j split₁₂)) (j split₂₁),
    integral_add' ((j bundle₁).add (j bundle₂)) (j split₁₂),integral_add' (j bundle₁) (j bundle₂)]
  simp only [h]

end ShiftedAuction.Menu
