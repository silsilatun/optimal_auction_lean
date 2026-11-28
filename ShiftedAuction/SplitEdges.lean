import ShiftedAuction.SaleCellWeights
import ShiftedAuction.WinnerSideIntegral

noncomputable section
namespace ShiftedAuction.Menu
open Set MeasureTheory Sale Rows

def splitVerticalHigh (v : ℝ × ℝ → ℝ) (a b : ℝ) :=
  lineTest v 1 0 (faceLower b)-(3*faceUpper a/2-1/2)*lineTest v (faceUpper a) 0 (faceLower b)
def splitVerticalLow (v : ℝ × ℝ → ℝ) (a b : ℝ) := 3*faceLower a/2*lineTest v (faceLower a) (faceUpper b) 1

private theorem two_sides (φ ψ : ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) (A B r t : ℝ) :
    (∫ x in r..t,A*φ x-B*ψ x) = A*(∫ x in r..t,φ x)-B*∫ x in r..t,ψ x := by
  have iφ : IntervalIntegrable (fun x => A*φ x) volume r t := (continuous_const.mul hφ).intervalIntegrable ..
  have iψ : IntervalIntegrable (fun x => B*ψ x) volume r t := (continuous_const.mul hψ).intervalIntegrable ..
  rw [intervalIntegral.integral_sub iφ iψ,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

theorem cross_flux (z : Bid) {v : ℝ × ℝ → ℝ} (hv : LipschitzWith 2 v) (w : ℝ → ℝ) :
    let F := fun a q => fderiv ℝ v q (saleVector z w a q)
    let C := saleCell z
    ((∫ q in C split₁₂,F split₁₂ q)+3*(∫ q in C split₁₂,v q))+
      ((∫ q in C split₂₁,F split₂₁ q)+3*(∫ q in C split₂₁,v q)) =
      splitVerticalHigh v z.1 z.2+splitVerticalLow v z.1 z.2+
      splitVerticalHigh (fun q => v q.swap) z.2 z.1+splitVerticalLow (fun q => v q.swap) z.2 z.1 := by
  let a : ℝ := z.1
  let b : ℝ := z.2
  have ha := face_intervals z.1.property z.2.property
  have hb := face_intervals z.2.property z.1.property
  have H₁ := split_physical_flux ha.2.1.2 hb.1.1 ((1,0):Allocation) hv
  have H₂ := split_physical_flux ha.1.1 hb.2.1.2 ((0,1):Allocation) hv
  have hV (x : ℝ) : Continuous (fun y : ℝ => v (x,y)) := hv.continuous.comp (continuous_const.prodMk continuous_id)
  have hH (y : ℝ) : Continuous (fun x : ℝ => v (x,y)) := hv.continuous.comp (continuous_id.prodMk continuous_const)
  change _+_ = _
  rw [show ((∫ q in saleCell z split₁₂,fderiv ℝ v q (saleVector z w split₁₂ q))+3*∫ q in saleCell z split₁₂,v q) = _ from H₁,
    show ((∫ q in saleCell z split₂₁,fderiv ℝ v q (saleVector z w split₂₁ q))+3*∫ q in saleCell z split₂₁,v q) = _ from H₂]
  simp only [two_sides _ _ (hV _) (hV _),two_sides _ _ (hH _) (hH _),splitVerticalHigh,
    splitVerticalLow,splitEntry,lineTest,Prod.swap_prod_mk,Prod.fst,Prod.snd]
  ring

end ShiftedAuction.Menu
