import ShiftedAuction.WinnerCapGeometry
import ShiftedAuction.WinnerBands
import ShiftedAuction.StreamRegularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The weak winner identity on the entire polygon, obtained by letting the
top truncation approach the vertex. The coordinate width vanishes there,
and the vertex itself is excluded by the half-open transverse interval. -/
noncomputable section
namespace ShiftedAuction.Menu
open Set MeasureTheory Boundary OuterField Filter Topology

private theorem regular_above_one (w : ℝ → ℝ) (l h : ℝ × ℝ)
    (hs : 1<sumValue h) (hs' : sumValue h<2) :
    DifferentiableAt ℝ (fun q => stream w q l) h := by
  have H := stream_regular (h:=h) (l:=l) (w:=fun _ => (0:ℝ)) (by linarith) hs' hs.ne'
    (by linarith) (differentiableAt_const 0)
  apply H.congr_of_eventuallyEq
  have hS : Continuous sumValue := by unfold sumValue; fun_prop
  filter_upwards [hS.continuousAt (lt_mem_nhds hs)] with q hq
  have hq' : 1<sumValue q := hq
  simp only [stream,alpha,ite_eq_right (show ¬sumValue q≤1/5 by linarith),ite_eq_right hq'.not_ge]

private theorem chart_normal (w : ℝ → ℝ) (l : ℝ×ℝ) {s : ℝ} (hs : 1<s) (hs' : s<2)
    (L W u : ℝ) :
    let P := fun t => (L+W*t,s-(L+W*t))
    W*(3*s/2-1)+deriv (fun t => stream w (P t) l) u =
      W*((field w (P u) l).1+(field w (P u) l).2) := by
  let P := fun t => (L+W*t,s-(L+W*t))
  let q := P u
  have hsum : sumValue q=s := by simp [q,P,sumValue]
  let D := fderiv ℝ (fun v => stream w v l) q
  have hD : HasFDerivAt (fun v => stream w v l) D q :=
    (regular_above_one w l q (by rwa [hsum]) (by rwa [hsum])).hasFDerivAt
  have h₁ := (hD.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have h₂ := (hD.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  change deriv (fun x => stream w (x,q.2) l) q.1=D (1,0) at h₁
  change deriv (fun y => stream w (q.1,y) l) q.2=D (0,1) at h₂
  have hX := ((hasDerivAt_id u).const_mul W).const_add L
  have hP : HasDerivAt P (W,-W) u := by
    simpa [P] using hX.prodMk (hX.const_sub s)
  have H := (hD.comp_hasDerivAt u hP).deriv
  change deriv (fun t => stream w (P t) l) u=D (W,-W) at H
  have he : D (W,-W)=W*(D (1,0)-D (0,1)) := by
    calc D (W,-W)=D (W • (((1,0):ℝ×ℝ)-(0,1))) := by congr 1; ext <;> simp
         _ = _ := by rw [map_smul,map_sub,smul_eq_mul]
  change W*(3*s/2-1)+deriv (fun t => stream w (P t) l) u=W*((field w q l).1+(field w q l).2)
  rw [H,he,field]
  simp only [h₁,h₂]
  dsimp [q,P]
  ring

theorem winnerTrace_tendsto_vertex (z : Bid) (w : ℝ → ℝ) {v : ℝ×ℝ→ℝ}
    (hz : total z<2) (hv : LocallyLipschitz v) :
    Tendsto (winnerTrace z w v) (𝓝[<] 2) (𝓝 0) := by
  have H := (physical_cap_vanishes w (bidPoint z) hz z.1.property.2 z.2.property.2 hv).1
  apply H.congr'
  have hL : ∀ᶠ s in 𝓝[<] (2:ℝ), (5/3:ℝ)<s :=
    (lt_mem_nhds (by norm_num : (5/3:ℝ)<2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hL,self_mem_nhdsWithin] with s hs hs'
  have hs₂ : s<2 := hs'
  obtain ⟨h₁,h₂⟩ := upper_cap_sides z hs.le
  rw [← cap_level_parameter,← intervalIntegral.integral_const_mul,winnerTrace]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [cellPoint,h₁,h₂,show 1-(s-1)=2-s by ring]
  have h := chart_normal w (bidPoint z) (by linarith : 1<s) hs₂ (s-1) (2-s) u
  dsimp only at h
  rw [h]
  unfold winnerCapEdge
  ring

private theorem winnerBand_subset (z : Bid) (a : ℝ) {d b : ℝ} (hd : d≤b) :
    winnerBand z a d ⊆ winnerBand z a b := fun _ h => ⟨⟨h.1.1,h.1.2.trans hd⟩,h.2⟩

theorem winnerBand_integral_tendsto (z : Bid) (a : ℝ) {f : ℝ×ℝ→ℝ}
    (hf : IntegrableOn f (winnerBand z a 2)) :
    Tendsto (fun d : ℝ => ∫ q in winnerBand z a d, f q) (𝓝[<] 2) (𝓝 (∫ q in winnerBand z a 2, f q)) := by
  classical
  let G (d : ℝ) := (winnerBand z a d).indicator f
  have ht : ∀ᶠ d in 𝓝[<] (2:ℝ), d<2 := self_mem_nhdsWithin
  have hI (d : ℝ) (hd : d≤2) : Integrable (G d) :=
    (integrable_indicator_iff (measurable_winnerBand ..)).2 (hf.mono_set (winnerBand_subset z a hd))
  have H : Tendsto (fun d : ℝ => ∫ q, G d q) (𝓝[<] 2) (𝓝 (∫ q, G 2 q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun q => ‖G 2 q‖)
    · filter_upwards [ht] with d hd; exact (hI d hd.le).aestronglyMeasurable
    · filter_upwards [ht] with d hd
      apply Filter.Eventually.of_forall
      intro q
      by_cases hq : q∈winnerBand z a d
      · simp only [G,indicator_of_mem hq,indicator_of_mem (winnerBand_subset z a hd.le hq),le_rfl]
      · simp only [G,indicator_of_notMem hq,norm_zero,norm_nonneg]
    · exact (hI 2 le_rfl).norm
    · apply Filter.Eventually.of_forall
      intro q
      apply tendsto_const_nhds.congr'
      by_cases hq : q∈winnerBand z a 2
      · have hq' : q.1+q.2 < 2 := by
          refine lt_of_le_of_ne hq.1.2 ?_
          intro he
          have Hq := hq.2
          change q.1∈Ioc (winnerLower z (q.1+q.2)) (winnerUpper z (q.1+q.2)) at Hq
          obtain ⟨h₁,h₂⟩ := upper_cap_sides z (by norm_num : (5/3:ℝ)≤2)
          rw [he,h₁,h₂] at Hq
          linarith [Hq.1,Hq.2]
        filter_upwards [(lt_mem_nhds hq').filter_mono nhdsWithin_le_nhds] with d hd
        have hqD : q∈winnerBand z a d := ⟨⟨hq.1.1,hd.le⟩,hq.2⟩
        simp [G,hq,hqD]
      · filter_upwards [ht] with d hd
        have hqD : q∉winnerBand z a d := fun hdq => hq (winnerBand_subset z a hd.le hdq)
        simp [G,hq,hqD]
  simpa only [G,integral_indicator (measurable_winnerBand ..)] using H

theorem WinnerBalance.to_vertex {z : Bid} {a : ℝ} {w : ℝ→ℝ} {v : ℝ×ℝ→ℝ}
    (ha : a<2) (hz : total z<2) (hv : LocallyLipschitz v)
    (hF : IntegrableOn (winnerIntegrand w z v) (winnerBand z a 2))
    (hV : IntegrableOn v (winnerBand z a 2))
    (H : ∀ d ∈ Ioo a 2, WinnerBalance z w v a d) :
    (∫ q in winnerBand z a 2,winnerIntegrand w z v q)+3*∫ q in winnerBand z a 2,v q =
      -winnerTrace z w v a+∫ s in a..2,winnerSide z v s := by
  have hL := (winnerBand_integral_tendsto z a hF).add ((winnerBand_integral_tendsto z a hV).const_mul 3)
  have hI : Tendsto (fun d : ℝ => ∫ s in a..d,winnerSide z v s) (𝓝 2)
      (𝓝 (∫ s in a..2,winnerSide z v s)) :=
    (intervalIntegral.continuous_primitive (winner_side_integrable z hv.continuous) a).continuousAt.tendsto
  have hR := ((winnerTrace_tendsto_vertex z w hz hv).sub_const (winnerTrace z w v a)).add
    (hI.mono_left nhdsWithin_le_nhds)
  have he : ∀ᶠ d in 𝓝[<] (2:ℝ), a<d := (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hEq : (fun d => (∫ q in winnerBand z a d,winnerIntegrand w z v q)+
      3*∫ q in winnerBand z a d,v q) =ᶠ[𝓝[<] (2:ℝ)] (fun d =>
      winnerTrace z w v d-winnerTrace z w v a+∫ s in a..d,winnerSide z v s) := by
    filter_upwards [he,self_mem_nhdsWithin] with d hlo hhi
    exact (H d ⟨hlo,hhi⟩).flux
  simpa using tendsto_nhds_unique (hL.congr' hEq) hR

theorem full_winner_green (z : Bid) (w : ℝ→ℝ) {v : ℝ×ℝ→ℝ}
    (hz : total z<2) (hv : LocallyLipschitz v)
    (hF : IntegrableOn (winnerIntegrand w z v) (winningCell z))
    (hV : IntegrableOn v (winningCell z)) (H : ∀ d ∈ Ioo (total z) 2, WinnerBalance z w v (total z) d) :
    (∫ q in winningCell z,winnerIntegrand w z v q)+3*∫ q in winningCell z,v q =
      -winnerTrace z w v (total z)+∫ s in total z..2,winnerSide z v s :=
  WinnerBalance.to_vertex hz hz hv hF hV H

end ShiftedAuction.Menu
