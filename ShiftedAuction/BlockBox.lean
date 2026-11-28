module
public import ShiftedAuction.BlockNet
import Mathlib.Tactic

/-! Passing from integer Bernstein control points to the density on the full cube. -/
namespace ShiftedAuction.BlockDensity
@[expose] public section
open BernsteinTensor Set
noncomputable section

private theorem half_cover {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ j : Fin 2, 2*x-j.val ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ≤ 1/2
  · refine ⟨0,?_⟩
    constructor <;> norm_num <;> linarith [hx.1]
  · refine ⟨1,?_⟩
    constructor <;> norm_num <;> linarith [hx.2]

private theorem quarter_cover {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ j : Fin 4, 4*x-j.val ∈ Icc (0:ℝ) 1 := by
  obtain ⟨i,hi⟩ := half_cover hx
  obtain ⟨j,hj⟩ := half_cover hi
  refine ⟨⟨2*i.val+j.val,by omega⟩,?_⟩
  constructor <;> push_cast <;> linarith [hj.1,hj.2]

def goodNet (i : Fin 6) (p : Fin 2) (q r : Fin 4) : Prop :=
  ∀ (x y : Fin 3) (z : Fin 5), 0 ≤ control (densityNet i) p q r x y z

instance (i p q r) : Decidable (goodNet i p q r) := by unfold goodNet; infer_instance

theorem momentFloor_lower_of_nets (hn : ∀ i p q r, goodNet i p q r)
    {z t A B : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (ha : A ∈ Icc 0 1) (hb : B ∈ Icc 0 1) :
    1/152 ≤ momentFloor z (z^2) (z^3) (z^4) (z^5) t A B := by
  obtain ⟨j,hj⟩ := half_cover ht
  obtain ⟨k,hk⟩ := quarter_cover ha
  obtain ⟨l,hl⟩ := quarter_cover hb
  apply lower_of_coefficients hz
  intro i
  have H := evaluate_on_box j k l hj hk hl (hn i j k l)
  rw [show ((j.val:ℝ)+(2*t-j.val))/2=t by ring,
    show ((k.val:ℝ)+(4*A-k.val))/4=A by ring,show ((l.val:ℝ)+(4*B-l.val))/4=B by ring,
    densityNet_evaluate] at H
  have hs : (0:ℝ) < netScale := by norm_num [netScale]
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hs).mp H)

end
end
end ShiftedAuction.BlockDensity
