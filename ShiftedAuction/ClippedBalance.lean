import ShiftedAuction.WinnerBands
import ShiftedAuction.ClippedPhysical
import ShiftedAuction.CornerBandGluing
import ShiftedAuction.WinnerBoundary
import ShiftedAuction.OuterEdges

noncomputable section
namespace ShiftedAuction.Menu
open MeasureTheory Set OuterField Boundary

theorem winner_piece_balance {z : Bid} {w : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hd : d < 2)
    (hz : total z ≤ c) (hc : 0 ≤ c) (b : AffineBand)
    (bounds : ∀ s ∈ Icc c d, b.left s = winnerLower z s ∧ b.right s = winnerUpper z s)
    (hwidth : ∀ s ∈ Ioc c d, b.left s < b.right s)
    {A v : ℝ × ℝ → ℝ} (hA : LocallyC11 A) (hv : LipschitzWith 2 v)
    (hE : ∀ q : ℝ × ℝ, sumValue q ∈ Icc c d → stream w q (bidPoint z) = A q)
    (hside : ∀ s ∈ Ioo c d,
      lateralValue w z (b.point (s,1)) (b.speed 1)*v (b.point (s,1))-
      lateralValue w z (b.point (s,0)) (b.speed 0)*v (b.point (s,0)) = winnerSide z v s) :
    WinnerBalance z w v c d := by
  let W := levelCell c d b.left b.right
  let V := v ∘ b.point
  let B := A ∘ b.point
  have hB : LocallyC11 B := hA.comp (LocallyC11.of_contDiff b.smooth)
  have hV : Continuous V := hv.continuous.comp b.smooth.continuous
  have hwm : W = winnerBand z c d := by
    ext q
    change (_ ∧ _) ↔ (_ ∧ _)
    by_cases hs : q.1+q.2 ∈ Ioc c d
    · rw [(bounds _ ⟨hs.1.le,hs.2⟩).1,(bounds _ ⟨hs.1.le,hs.2⟩).2]
    · simp [hs]
  have hbox (s : ℝ) (hs : s ∈ Ioc c d) : 0 ≤ b.left s ∧ b.right s ≤ s := by
    obtain ⟨l,r⟩ := bounds s ⟨hs.1.le,hs.2⟩
    rw [l,r]
    exact ⟨(le_max_left 0 _).trans (le_max_left ..),
      (min_le_right ..).trans (sub_le_self _ (le_max_left ..))⟩
  have hsquare : W ⊆ fullBand c d := by
    intro q hq
    exact ⟨hq.1,(hbox _ hq.1).1.trans_lt hq.2.1,hq.2.2.trans (hbox _ hq.1).2⟩
  have hdiff := hA.contDiff.differentiable (by decide)
  have eqF : winnerIntegrand w z v =ᵐ[volume.restrict W] fun q => fderiv ℝ v q (streamVector A q) := by
    have H := ae_mono (Measure.restrict_mono hsquare le_rfl) (outer_field_on_band hdiff hE)
    filter_upwards [H] with q hq
    exact congrArg (fderiv ℝ v q) hq
  have iF := (streamVector_integrableOn (a:=c) (b:=d) hA hv).mono_set hsquare
  have iV := (hv.continuous.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc) (μ:=volume)).mono_set (levelCell_subset_square hbox)
  have normLine (s u : ℝ) : sumValue (b.point (s,u)) = s := by simp [AffineBand.point,cellPoint,sumValue]
  have line (s : ℝ) (hs : s ∈ Icc c d) :
      (∫ u in (0:ℝ)..1,b.levelFlux B (s,u)*V (s,u)) = winnerTrace z w v s := by
    have H : (fun t => stream w (b.point (s,t)) (bidPoint z)) = fun t => B (s,t) := by
      funext t; exact hE _ (by rwa [normLine])
    simp only [winnerTrace,cellPoint,← (bounds s hs).1,← (bounds s hs).2]
    change _ = ∫ u in (0:ℝ)..1, (b.width s*(3*s/2-1)+deriv (fun t => stream w (b.point (s,t)) (bidPoint z)) u)*V (s,u)
    rw [H]
    apply intervalIntegral.integral_congr
    intro u _
    have hdB := ((hB.contDiff.differentiable (by decide) (s,u)).hasFDerivAt.comp_hasDerivAt u
      (HasDerivAt.prodMk (hasDerivAt_const u s) (hasDerivAt_id u))).deriv
    change deriv (fun t => B (s,t)) u = _ at hdB
    change b.levelFlux B (s,u)*V (s,u) = (b.width s*(3*s/2-1)+deriv (fun t => B (s,t)) u)*V (s,u)
    rw [hdB]; rfl
  have iLine (s : ℝ) : IntervalIntegrable (fun u => b.levelFlux B (s,u)*V (s,u)) volume 0 1 := by
    have ht : Continuous (partialY B) := continuous_partial hB (0,1)
    apply Continuous.intervalIntegrable
    change Continuous (fun u => (b.width s*(3*s/2-1)+partialY B (s,u))*V (s,u))
    fun_prop
  have side : (∫ s in c..d,b.lateralFlux B (s,1)*V (s,1)-b.lateralFlux B (s,0)*V (s,0)) =
      ∫ s in c..d,winnerSide z v s := by
    apply intervalIntegral.integral_congr_Ioo_of_le hcd
    intro s hs
    have normal (u : ℝ) : b.lateralFlux B (s,u) = lateralValue w z (b.point (s,u)) (b.speed u) := by
      unfold lateralValue
      rw [equal_field_at hdiff hE (show sumValue (b.point (s,u)) ∈ Ioo c d by rwa [normLine])]
      exact (b.normals hdiff s u).2.symm
    change b.lateralFlux B (s,1)*V (s,1)-b.lateralFlux B (s,0)*V (s,0) = _
    rw [normal,normal]; exact hside s hs
  refine ⟨hwm ▸ iF.congr_fun_ae eqF.symm,hwm ▸ iV,winner_side_integrable _ hv.continuous _ _,?_⟩
  have green := b.physical_green hcd hwidth hbox hA hv
  change (∫ q in W,fderiv ℝ v q (streamVector A q)) = (∫ u in (0:ℝ)..1,
    b.levelFlux B (d,u)*V (d,u)-b.levelFlux B (c,u)*V (c,u)) +
    (∫ s in c..d,b.lateralFlux B (s,1)*V (s,1)-b.lateralFlux B (s,0)*V (s,0))-3*∫ q in W,v q at green
  rw [← hwm,integral_congr_ae eqF,green,side,intervalIntegral.integral_sub (iLine d) (iLine c),
    line d ⟨hcd,le_rfl⟩,line c ⟨le_rfl,hcd⟩]
  ring

end ShiftedAuction.Menu
