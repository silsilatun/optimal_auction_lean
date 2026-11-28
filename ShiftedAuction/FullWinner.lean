import ShiftedAuction.WinnerSweep
import ShiftedAuction.WinnerLimit
import ShiftedAuction.WinnerSideIntegral
import ShiftedAuction.CornerLowExterior
import ShiftedAuction.SalePartition

noncomputable section
namespace ShiftedAuction.Menu
open Set MeasureTheory OuterField Boundary

def lowWinnerIdentity (z : Bid) (w : ℝ → ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  (∫ q in aboveLevel (total z),winnerIntegrand w z v q) =
    (∫ y : Coordinate,v (1,y))+(∫ x : Coordinate,v (x,1))-
    streamTrace (fun q => stream w q (bidPoint z)) v (total z)-3*∫ q in aboveLevel (total z),v q

theorem coordinate_line (f : ℝ → ℝ) : (∫ t : Coordinate,f t) = ∫ t in (0:ℝ)..1,f t := by
  rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

theorem winner_green (z : Bid) (w : ℝ → ℝ) {v : ℝ × ℝ → ℝ} (hv : LipschitzWith 2 v)
    (ht : total z < 2) (hF : IntegrableOn (winnerIntegrand w z v) (winningCell z))
    (hsmall : total z < 1/3 → lowWinnerIdentity z w v) :
    (∫ q in winningCell z,winnerIntegrand w z v q)+3*∫ q in winningCell z,v q =
      -winnerTrace z w v (total z)+winnerVertical v z.1 z.2+winnerVertical (fun q => v q.swap) z.2 z.1 := by
  by_cases hz : 1/3 ≤ total z
  · have hV : IntegrableOn v (winningCell z) :=
      (hv.continuous.continuousOn.integrableOn_compact (show IsCompact bidSquare from isCompact_Icc.prod isCompact_Icc)
        (μ:=volume)).mono_set (saleCell_subset z .bundle₁)
    rw [full_winner_green z w ht hv.locallyLipschitz hF hV
      (fun d hd => regular_truncated_winner z w hv hz le_rfl hd.1.le hd.2),winner_side_integral z hv.continuous]
    ring
  have h := hsmall (lt_of_not_ge hz)
  have hs : (z.1:ℝ)+(z.2:ℝ) < 1/3 := lt_of_not_ge hz
  have us : faceLower z.1=0 := max_eq_left (by linarith [z.2.property.1])
  have vs : faceLower z.2=0 := max_eq_left (by linarith [z.1.property.1])
  have b₁ := face_intervals z.1.property z.2.property
  have b₂ := face_intervals z.2.property z.1.property
  have corners : winningCell z =ᵐ[volume] aboveLevel (total z) := by
    filter_upwards [ae_off_level_graph (f:=fun _ => (0:ℝ)) measurable_const,
      ae_off_level_graph (f:=fun s => s-1) (measurable_id.sub measurable_const)] with q h₁ h₂
    apply propext
    change (q.1+q.2∈Ioc (total z) 2 ∧ q.1∈Ioc (max (faceLower z.1) (q.1+q.2-1))
      (min 1 (q.1+q.2-faceLower z.2))) ↔ (q.1∈Icc 0 1 ∧ q.2∈Icc 0 1) ∧ total z < q.1+q.2
    simp only [us,vs,sub_zero,mem_Ioc,mem_Icc,max_lt_iff,le_min_iff]
    constructor
    · rintro ⟨⟨hs,_⟩,⟨hx,hy⟩,hx',hy'⟩
      exact ⟨⟨⟨hx.le,hx'⟩,⟨by linarith,by linarith⟩⟩,hs⟩
    · rintro ⟨⟨⟨hx,hx'⟩,hy,hy'⟩,hs⟩
      exact ⟨⟨hs,by linarith⟩,⟨lt_of_le_of_ne hx h₁.symm,lt_of_le_of_ne (by linarith) h₂.symm⟩,hx',by linarith⟩
  have wt : winnerLower z (total z)=0 := by
    change max (faceLower z.1) (total z-1)=0
    rw [us,max_eq_left (by change (z.1:ℝ)+(z.2:ℝ)-1≤0; linarith)]
  have wu : winnerUpper z (total z)=total z := by
    change min 1 (total z-faceLower z.2)=total z
    rw [vs,sub_zero,min_eq_right (by change (z.1:ℝ)+(z.2:ℝ) ≤ 1; linarith)]
  have et : winnerTrace z w v (total z)=streamTrace (fun q => stream w q (bidPoint z)) v (total z) := by
    simp [winnerTrace,streamTrace,bandPoint,cellPoint,wt,wu]
  have es : tieStart z.1 z.2=0 := b₁.2.2.2.2.2.1.trans (by rw [us,max_eq_left (by linarith)])
  have er : tieStart z.2 z.1=0 := b₂.2.2.2.2.2.1.trans (by rw [vs,max_eq_left (by linarith)])
  unfold lowWinnerIdentity at h
  rw [setIntegral_congr_set corners,setIntegral_congr_set corners,et]
  simp only [winnerVertical,us,vs,es,er,mul_zero,zero_div,zero_mul,sub_zero,lineTest,Prod.swap_prod_mk]
  rw [coordinate_line (fun t => v (1,t)),coordinate_line (fun t => v (t,1))] at h
  linarith only [h]

end ShiftedAuction.Menu
