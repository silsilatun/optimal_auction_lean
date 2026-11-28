import ShiftedAuction.Symmetry
import ShiftedAuction.PolygonRows
import ShiftedAuction.CornerPartition

/-! The four cells on a fixed-opponent slice. Winner bands have horizontal
coordinate between two clipped affine functions of the winner's total. -/
noncomputable section
namespace ShiftedAuction.Menu
open Set MeasureTheory Sale Boundary

def winnerLower (z : Bid) (s : ℝ) := max (max 0 ((z.1:ℝ)-1/3)) (s-1)
def winnerUpper (z : Bid) (s : ℝ) := min 1 (s-max 0 ((z.2:ℝ)-1/3))
def winningCell (z : Bid) := levelCell (total z) 2 (winnerLower z) (winnerUpper z)
def losingCell (z : Bid) := Rows.polygon (min 1 ((z.1:ℝ)+1/3)) (min 1 ((z.2:ℝ)+1/3)) (total z)

private theorem higher_wins {y z : Bid} (h : z ∈ loserPolygon y) (ht : total z ≤ total y) :
    soldWinner (y,z) = bundle₁ := by
  have H := (soldMax_le_opponent_iff z y).mpr h
  rw [soldMax_swap] at H
  have hm : bundleMax (y,z) = total y := max_eq_left ht
  have hs : splitMax (y,z) ≤ bundleMax (y,z) := by
    rw [hm]; exact (le_max_right _ _).trans H
  simp [soldWinner,hs,soldScore,ht]

private theorem lower_loses {y z : Bid} (h : y ∈ loserPolygon z) (ht : total y < total z) :
    soldWinner (y,z) = bundle₂ := by
  have H := (soldMax_le_opponent_iff y z).mpr h
  have hm : bundleMax (y,z) = total z := max_eq_right ht.le
  have hs : splitMax (y,z) ≤ bundleMax (y,z) := by
    rw [hm]; exact (le_max_right _ _).trans H
  simp [soldWinner,hs,soldScore,ht.not_ge]

theorem winner_cell_width (z : Bid) {s : ℝ} (hs : total z ≤ s) (ht : s ≤ 2) :
    winnerLower z s ≤ winnerUpper z s := by
  have za := z.1.property
  have zb := z.2.property
  unfold total at hs
  unfold winnerLower winnerUpper
  rcases le_total 0 ((z.2:ℝ)-1/3) with h | h
  · rw [max_eq_right h,max_le_iff,max_le_iff]
    simp only [le_min_iff]
    constructor <;> constructor <;> first | constructor <;> linarith [za.1,za.2,zb.1,zb.2] | linarith [za.1,za.2,zb.1,zb.2]
  · rw [max_eq_left h,sub_zero,max_le_iff,max_le_iff]
    simp only [le_min_iff]
    constructor <;> constructor <;> first | constructor <;> linarith [za.1,za.2,zb.1,zb.2] | linarith [za.1,za.2,zb.1,zb.2]

/-- Outside lines of zero area the menu labels agree with the physical
half-open integration domains, including the rectangular split-sale pieces. -/
theorem physical_bundle_cells (z : Bid) :
    ∀ᵐ y : Bid,
      (soldWinner (y,z) = bundle₁ ↔ bidPoint y ∈ winningCell z) ∧
      (soldWinner (y,z) = bundle₂ ↔ bidPoint y ∈ losingCell z) := by
  have off (c : ℝ) : ∀ᵐ v : Coordinate, (v:ℝ) ≠ c := by
    by_cases h : c ∈ Icc (0:ℝ) 1
    · let t : Coordinate := ⟨c,h⟩
      filter_upwards [Measure.ae_ne volume t] with x hx
      exact fun he => hx (Subtype.ext he)
    · exact .of_forall fun x he => h (he ▸ x.property)
  have fst (c : ℝ) : ∀ᵐ y : Bid, (y.1:ℝ) ≠ c :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Coordinate)) (ν := volume)).tendsto_ae (off c)
  have snd (c : ℝ) : ∀ᵐ y : Bid, (y.2:ℝ) ≠ c :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Coordinate)) (ν := volume)).tendsto_ae (off c)
  filter_upwards [ae_level_ne (total z),fst 0,snd 0,snd 1,fst ((z.1:ℝ)-1/3)] with y hn hx hy h₁ hf
  have hposX := lt_of_le_of_ne y.1.property.1 (Ne.symm hx)
  have hposY := lt_of_le_of_ne y.2.property.1 (Ne.symm hy)
  have hltY := lt_of_le_of_ne y.2.property.2 h₁
  have ha := y.1.property.2
  have hb := y.2.property.2
  have hS := soldWinner_score (y,z)
  have hw : bidPoint y ∈ winningCell z ↔ total z < total y ∧ z ∈ loserPolygon y := by
    change (total z < total y ∧ total y ≤ 2) ∧ winnerLower z (total y) < (y.1:ℝ) ∧ (y.1:ℝ) ≤ winnerUpper z (total y) ↔ _
    simp only [winnerLower,winnerUpper,max_lt_iff,le_min_iff,loserPolygon,mem_setOf_eq]
    unfold total at *
    rcases le_total 0 ((z.2:ℝ)-1/3) with h | h
    · rw [max_eq_right h]
      constructor
      · rintro ⟨⟨hs,_⟩,⟨⟨_,hf'⟩,_⟩,_,hg⟩
        exact ⟨hs,hs.le,by linarith,by linarith⟩
      · rintro ⟨hs,_,hx',hy'⟩
        have he := lt_of_le_of_ne (show (z.1:ℝ)-1/3 ≤ y.1 by linarith) (Ne.symm hf)
        exact ⟨⟨hs,by linarith⟩,⟨⟨hposX,he⟩,by linarith⟩,ha,by linarith⟩
    · rw [max_eq_left h,sub_zero]
      constructor
      · rintro ⟨⟨hs,_⟩,⟨⟨_,hf'⟩,_⟩,_,hg⟩
        exact ⟨hs,hs.le,by linarith,by linarith⟩
      · rintro ⟨hs,_,hx',hy'⟩
        have he := lt_of_le_of_ne (show (z.1:ℝ)-1/3 ≤ y.1 by linarith) (Ne.symm hf)
        exact ⟨⟨hs,by linarith⟩,⟨⟨hposX,he⟩,by linarith⟩,ha,by linarith⟩
  have hl : bidPoint y ∈ losingCell z ↔ y ∈ loserPolygon z := by
    rw [losingCell,Rows.polygon_mem]
    simp only [bidPoint,le_min_iff,loserPolygon,mem_setOf_eq,total]
    tauto
  constructor
  · rw [hw]
    constructor
    · intro h
      rw [h] at hS
      change total y = soldMax (y,z) at hS
      refine ⟨lt_of_le_of_ne ((soldScore_le (y,z) bundle₂).trans_eq hS.symm) (Ne.symm hn),?_⟩
      apply (soldMax_le_opponent_iff z y).mp
      rw [soldMax_swap]; exact hS.ge
    · exact fun h => higher_wins h.2 h.1.le
  · rw [hl]
    constructor
    · intro h
      rw [h] at hS
      exact (soldMax_le_opponent_iff y z).mp hS.ge
    · intro h
      exact lower_loses h (lt_of_le_of_ne h.1 hn)

end ShiftedAuction.Menu
