module
public import ShiftedAuction.BlockControls
import Mathlib.Tactic

namespace ShiftedAuction.BlockDensity
@[expose] public section

macro "check_panels" : tactic =>
  `(tactic| (intro p q r; fin_cases p <;> fin_cases q <;> fin_cases r <;> decide +kernel))

set_option maxHeartbeats 3000000 in
private theorem panels0 : ∀ p q r, panelOK 0 p q r := by check_panels
set_option maxHeartbeats 3000000 in
private theorem panels1 : ∀ p q r, panelOK 1 p q r := by check_panels
set_option maxHeartbeats 3000000 in
private theorem panels2 : ∀ p q r, panelOK 2 p q r := by check_panels
set_option maxHeartbeats 3000000 in
private theorem panels3 : ∀ p q r, panelOK 3 p q r := by check_panels
set_option maxHeartbeats 3000000 in
private theorem panels4 : ∀ p q r, panelOK 4 p q r := by check_panels
set_option maxHeartbeats 3000000 in
private theorem panels5 : ∀ p q r, panelOK 5 p q r := by check_panels

theorem all_panels (i : Fin 6) (p q r) : panelOK i p q r := by
  fin_cases i
  · exact panels0 p q r
  · exact panels1 p q r
  · exact panels2 p q r
  · exact panels3 p q r
  · exact panels4 p q r
  · exact panels5 p q r

theorem momentFloor_lower {z t A B : ℝ} (hz : z ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (ha : A ∈ Set.Icc 0 1) (hb : B ∈ Set.Icc 0 1) :
    1/152 ≤ momentFloor z (z^2) (z^3) (z^4) (z^5) t A B :=
  momentFloor_lower_of_nets (fun i j k l => goodNet_of_panel (all_panels i j k l)) hz ht ha hb

end
end ShiftedAuction.BlockDensity
