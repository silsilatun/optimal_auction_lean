import ShiftedAuction.PolygonGreenMeasure
import ShiftedAuction.PolygonDiagonal
import ShiftedAuction.FullWinner
import ShiftedAuction.SplitEdges

noncomputable section
namespace ShiftedAuction.Rows
open Set MeasureTheory Menu Sale Boundary OuterField

/-- Summing the four sale regions yields the weak identity on the bidder's
whole type square. Every internal edge occurs twice with opposite signs. -/
theorem full_square_law (z : Bid) (w : ℝ → ℝ) {V : Bid → Allocation}
    (hi : Integrable V volume) (hvect : ∀ y,V y=saleVector z w (soldWinner (y,z)) (bidPoint y))
    (hs : 0 < total z) (ht : total z < 2) (h₁ : total z ≠ 1) (h₅ : total z ≠ 1/5)
    (hw : DifferentiableAt ℝ w (total z))
    (hA : total z < 1/3 → ∃ dw,HasDerivAt (activeWeight w) dw (total z) ∧
      LowSigns (total z) (activeWeight w (total z)) dw)
    (htie : ∀ x y,tieFlux w (total z) x y=tieFlux w (total z) y x)
    (hlow : ∀ v : ℝ×ℝ→ℝ,LipschitzWith 2 v → total z < 1/3 → lowWinnerIdentity z w v) :
    HasSliceLaw V (physicalLoser w (bidPoint z)) := by
  intro v hv
  let F (a : Sale) (q : ℝ × ℝ) := fderiv ℝ v q (saleVector z w a q)
  let C := saleCell z
  have hI (a : Sale) : IntegrableOn (F a) (C a) := cell_gradient_integrable hi hvect hv a
  have hV (a : Sale) : IntegrableOn v (C a) :=
    (hv.continuous.continuousOn.integrableOn_compact
      (show IsCompact bidSquare from isCompact_Icc.prod isCompact_Icc) (μ:=volume)).mono_set (saleCell_subset z a)
  have grad := integral_sale_partition z F hI
  have area := integral_sale_partition z (fun _ => v) hV
  have hg : (∫ y : Bid,fderiv ℝ v (bidPoint y) (V y)) =
      (∫ q in C bundle₁,F bundle₁ q)+(∫ q in C bundle₂,F bundle₂ q)+
      (∫ q in C split₁₂,F split₁₂ q)+∫ q in C split₂₁,F split₂₁ q := by
    simpa only [F,hvect] using grad
  have win := winner_green z w hv ht (hI bundle₁) (hlow v hv)
  have lose := physical_loser_green (h:=bidPoint z) w z.1.property z.2.property hs ht h₁ hA hv
  have exit := exit_with_diagonal z w hs ht h₁ h₅ hw (fun h => by
    obtain ⟨d,hd,_⟩ := hA h; exact ⟨d,hd⟩) htie hv.continuous
  have split := cross_flux z hv w
  have edges {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      winnerVertical f a b+loserVertical f a b+splitVerticalHigh f a b+splitVerticalLow f a b=lineTest f 1 0 1 :=
    vertical_edges_cancel ha hb hf
  have vert := edges z.1.property z.2.property hv.continuous
  have hor := edges z.2.property z.1.property (hv.continuous.comp continuous_swap)
  have ec (f : ℝ × ℝ → ℝ) : lineTest f 1 0 1=(∫ y : Coordinate,f (1,y)) :=
    (coordinate_line (fun t => f (1,t))).symm
  rw [ec] at vert hor
  change _ = ∫ t : Coordinate,v (t,1) at hor
  simp only [Function.comp_def] at hor
  rw [exit] at lose
  change (∫ q in C bundle₁,F bundle₁ q)+3*∫ q in C bundle₁,v q=_ at win
  change physicalLoser w (bidPoint z) v+(∫ q in C bundle₂,F bundle₂ q)+3*∫ q in C bundle₂,v q=_ at lose
  change ((∫ q in C split₁₂,F split₁₂ q)+3*∫ q in C split₁₂,v q)+
    ((∫ q in C split₂₁,F split₂₁ q)+3*∫ q in C split₂₁,v q)=_ at split
  change (∫ y : Bid,v (bidPoint y))=(∫ q in C bundle₁,v q)+(∫ q in C bundle₂,v q)+
    (∫ q in C split₁₂,v q)+∫ q in C split₂₁,v q at area
  unfold squareFunctional
  rw [hg,area]
  linarith only [win,lose,split,vert,hor]

end ShiftedAuction.Rows
