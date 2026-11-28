import ShiftedAuction.CornerBand
import ShiftedAuction.PhysicalCells

noncomputable section
namespace ShiftedAuction.Menu
open Set MeasureTheory Boundary OuterField Filter Topology

def winnerBand (z : Bid) (a b : ℝ) := levelCell a b (winnerLower z) (winnerUpper z)
def winnerTrace (z : Bid) (w : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (s : ℝ) :=
  let P := cellPoint (winnerLower z) (winnerUpper z) s
  ∫ u in (0:ℝ)..1, ((winnerUpper z s-winnerLower z s)*(3*s/2-1)+
    deriv (fun t => stream w (P t) (bidPoint z)) u)*v (P u)

def winnerSide (z : Bid) (v : ℝ × ℝ → ℝ) (s : ℝ) :=
  let u := max 0 ((z.1:ℝ)-1/3)
  let t := max 0 ((z.2:ℝ)-1/3)
  (if s ≤ 1+t then -(3*t/2)*v (s-t,t) else v (1,s-1)) -
    (if s ≤ 1+u then 3*u/2*v (u,s-u) else -v (s-1,1))

def winnerIntegrand (w : ℝ → ℝ) (z : Bid) (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  fderiv ℝ v q (field w q (bidPoint z))

def lateralValue (w : ℝ → ℝ) (z : Bid) (q : ℝ × ℝ) (speed : ℝ) :=
  let k := field w q (bidPoint z)
  k.1-speed*(k.1+k.2)

structure WinnerBalance (z : Bid) (w : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (a b : ℝ) : Prop where
  regular : IntegrableOn (winnerIntegrand w z v) (winnerBand z a b)
  potential : IntegrableOn v (winnerBand z a b)
  side : IntervalIntegrable (winnerSide z v) volume a b
  flux : (∫ q in winnerBand z a b,winnerIntegrand w z v q) + 3*∫ q in winnerBand z a b,v q =
    winnerTrace z w v b-winnerTrace z w v a+∫ s in a..b,winnerSide z v s

theorem measurable_winnerBand (z : Bid) (a b : ℝ) : MeasurableSet (winnerBand z a b) := by
  have hL : Measurable (winnerLower z) := by unfold winnerLower; fun_prop
  have hR : Measurable (winnerUpper z) := by unfold winnerUpper; fun_prop
  exact measurableSet_levelCell hL hR

theorem winner_side_integrable (z : Bid) {v : ℝ × ℝ → ℝ} (hv : Continuous v) (a b : ℝ) :
    IntervalIntegrable (winnerSide z v) volume a b := by
  have piece (k : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      IntervalIntegrable (fun s => if s ≤ k then f s else g s) volume a b := by
    apply intervalIntegrable_iff.mpr
    apply Integrable.piecewise (s := Iic k) measurableSet_Iic.nullMeasurableSet
    · exact (intervalIntegrable_iff.mp (hf.intervalIntegrable ..)).integrableOn
    · exact (intervalIntegrable_iff.mp (hg.intervalIntegrable ..)).integrableOn
  unfold winnerSide
  exact (piece _ (by fun_prop) (by fun_prop)).sub (piece _ (by fun_prop) (by fun_prop))

theorem WinnerBalance.join {z w v a b d} (hab : a ≤ b) (hbd : b ≤ d)
    (L : WinnerBalance z w v a b) (R : WinnerBalance z w v b d) : WinnerBalance z w v a d := by
  have h : winnerBand z a d = winnerBand z a b ∪ winnerBand z b d := by
    ext q; change (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [← Ioc_union_Ioc_eq_Ioc hab hbd,mem_union]; tauto
  have hj : Disjoint (winnerBand z a b) (winnerBand z b d) := by
    apply disjoint_left.mpr; intro q h₁ h₂; exact (not_lt_of_ge h₁.1.2) h₂.1.1
  refine ⟨h ▸ L.regular.union R.regular,h ▸ L.potential.union R.potential,L.side.trans R.side,?_⟩
  rw [h,setIntegral_union hj (measurable_winnerBand ..) L.regular R.regular,
    setIntegral_union hj (measurable_winnerBand ..) L.potential R.potential,
    ← intervalIntegral.integral_add_adjacent_intervals L.side R.side]
  linarith only [L.flux,R.flux]

theorem WinnerBalance.refl (z w v a) : WinnerBalance z w v a a := by
  have he : winnerBand z a a = ∅ := by
    ext q; simp [winnerBand,levelCell]
  constructor <;> simp [he]

theorem equal_field_at {w : ℝ → ℝ} {l : ℝ × ℝ} {a b : ℝ} {A : ℝ × ℝ → ℝ}
    (hA : Differentiable ℝ A) (hE : ∀ q : ℝ × ℝ, sumValue q ∈ Icc a b → stream w q l = A q)
    {q : ℝ × ℝ} (hq : sumValue q ∈ Ioo a b) : field w q l = streamVector A q := by
  have D : ∀ᶠ t in nhds q, stream w t l = A t := by
    have hc : Continuous sumValue := by unfold sumValue; fun_prop
    filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds hq)] with x hx
    exact hE x ⟨hx.1.le,hx.2.le⟩
  have hy := (show ContinuousAt (fun u : ℝ => (q.1,u)) q.2 by fun_prop).tendsto D
  have hx := (show ContinuousAt (fun u : ℝ => (u,q.2)) q.1 by fun_prop).tendsto D
  have ey := ((hA q).hasFDerivAt.comp_hasDerivAt q.2
    (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))).deriv
  have ex := ((hA q).hasFDerivAt.comp_hasDerivAt q.1
    (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))).deriv
  have ey' : (fun u => stream w (q.1,u) l) =ᶠ[nhds q.2] fun u => A (q.1,u) := hy
  have ex' : (fun u => stream w (u,q.2) l) =ᶠ[nhds q.1] fun u => A (u,q.2) := hx
  change deriv (fun t => A (q.1,t)) q.2 = _ at ey
  change deriv (fun t => A (t,q.2)) q.1 = _ at ex
  simp only [field,streamVector,ey'.deriv_eq,ex'.deriv_eq,ey,ex,partialX,partialY]

end ShiftedAuction.Menu
