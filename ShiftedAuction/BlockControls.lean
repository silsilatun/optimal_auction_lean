module
public import ShiftedAuction.BlockBox
import Mathlib.Tactic

/-! Integer weights for subdivisions into halves and quarters. All entries are
compared with the blossom recurrence before they are used in the sign checks. -/
namespace ShiftedAuction.BlockDensity
@[expose] public section
open BernsteinTensor

def w22 : Fin 2 → Fin 3 → Fin 3 → ℤ :=
  ![![![4, 0, 0], ![2, 2, 0], ![1, 2, 1]],
    ![![1, 2, 1], ![0, 2, 2], ![0, 0, 4]]]

theorem w22_eq : ∀ j k i, w22 j k i = subWeight 2 2 j k i := by decide +kernel

def w24 : Fin 4 → Fin 3 → Fin 3 → ℤ :=
  ![![![16, 0, 0], ![12, 4, 0], ![9, 6, 1]],
    ![![9, 6, 1], ![6, 8, 2], ![4, 8, 4]],
    ![![4, 8, 4], ![2, 8, 6], ![1, 6, 9]],
    ![![1, 6, 9], ![0, 4, 12], ![0, 0, 16]]]

theorem w24_eq : ∀ j k i, w24 j k i = subWeight 2 4 j k i := by decide +kernel

def w44 : Fin 4 → Fin 5 → Fin 5 → ℤ :=
  ![![![256, 0, 0, 0, 0], ![192, 64, 0, 0, 0], ![144, 96, 16, 0, 0], ![108, 108, 36, 4, 0], ![81, 108, 54, 12, 1]],
    ![![81, 108, 54, 12, 1], ![54, 108, 72, 20, 2], ![36, 96, 88, 32, 4], ![24, 80, 96, 48, 8], ![16, 64, 96, 64, 16]],
    ![![16, 64, 96, 64, 16], ![8, 48, 96, 80, 24], ![4, 32, 88, 96, 36], ![2, 20, 72, 108, 54], ![1, 12, 54, 108, 81]],
    ![![1, 12, 54, 108, 81], ![0, 4, 36, 108, 108], ![0, 0, 16, 96, 144], ![0, 0, 0, 64, 192], ![0, 0, 0, 0, 256]]]

theorem w44_eq : ∀ j k i, w44 j k i = subWeight 4 4 j k i := by decide +kernel

def smallControl (c : Net) (p : Fin 2) (q r : Fin 4) (x y : Fin 3) (z : Fin 5) : ℤ :=
  ∑ i, w22 p x i * ∑ j, w24 q y j * ∑ k, w44 r z k * c i j k

theorem smallControl_eq (c : Net) (p q r x y z) :
    smallControl c p q r x y z = control c p q r x y z := by
  simp only [smallControl,BernsteinTensor.control,w22_eq,w24_eq,w44_eq]

def panelOK (i : Fin 6) (p : Fin 2) (q r : Fin 4) : Prop :=
  ∀ (x y : Fin 3) (z : Fin 5), 0 ≤ smallControl (densityNet i) p q r x y z

instance (i p q r) : Decidable (panelOK i p q r) := by unfold panelOK; infer_instance

theorem goodNet_of_panel {i p q r} (h : panelOK i p q r) : goodNet i p q r := by
  intro x y z
  rw [← smallControl_eq]
  exact h x y z

end
end ShiftedAuction.BlockDensity
