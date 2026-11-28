import ShiftedAuction.Slices
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp

noncomputable section
open MeasureTheory Set
namespace ShiftedAuction

private theorem interval_eq_unit (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, f x) = ∫ x : Coordinate, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact (integral_subtype measurableSet_Icc f).symm

@[simp] private theorem clip_coe (x : Coordinate) : clip x = x := Set.projIcc_val _ x

namespace BidderSlice

theorem first_edge (s : BidderSlice) {c : ℝ} (h : s.IC c) (b : Coordinate) :
    (∫ x : Coordinate, (x:ℝ) * (s.alloc (x,b)).1) =
      s.utility c (1,b) - ∫ x : Coordinate, s.utility c (x,b) := by
  have H := (s.first b).weighted_allocation (s.first_truthful h b)
  simp only [interval_eq_unit, CoordinateMenu.payoff, first, clip_coe] at H
  simpa [utility, valuation, clip, Set.projIcc_right] using H

theorem second_edge (s : BidderSlice) {c : ℝ} (h : s.IC c) (a : Coordinate) :
    (∫ x : Coordinate, (x:ℝ) * (s.alloc (a,x)).2) =
      s.utility c (a,1) - ∫ x : Coordinate, s.utility c (a,x) := by
  have H := (s.second a).weighted_allocation (s.second_truthful h a)
  simp only [interval_eq_unit, CoordinateMenu.payoff, second, clip_coe] at H
  simpa [utility, valuation, clip, Set.projIcc_right, add_comm] using H

private theorem weighted_integrable {s : BidderSlice} (hq : Measurable s.alloc) :
    Integrable (fun y : Bid => (y.1:ℝ) * (s.alloc y).1) volume ∧
    Integrable (fun y : Bid => (y.2:ℝ) * (s.alloc y).2) volume := by
  constructor
  · apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg y.1.property.1 (s.range₁ y).1)]
    exact mul_le_one₀ y.1.property.2 (s.range₁ y).1 (s.range₁ y).2
  · apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg y.2.property.1 (s.range₂ y).1)]
    exact mul_le_one₀ y.2.property.2 (s.range₂ y).1 (s.range₂ y).2

/-- The two edge values include the boundary traces, even though the type distribution
assigns measure zero to the edges. Integrability of utility yields integrability of both
traces by the coordinate-envelope identities. -/
theorem square_identity (s : BidderSlice) {c : ℝ} (hi : s.IC c)
    (hq : Measurable s.alloc) (hU : Integrable (s.utility c) volume) :
    (∫ y : Bid, (y.1:ℝ)*(s.alloc y).1 + (y.2:ℝ)*(s.alloc y).2 - s.utility c y) =
      (∫ b : Coordinate, s.utility c (1,b)) + (∫ a : Coordinate, s.utility c (a,1))
      - 3 * ∫ y : Bid, s.utility c y := by
  let f := fun y : Bid => (y.1:ℝ)*(s.alloc y).1
  let g := fun y : Bid => (y.2:ℝ)*(s.alloc y).2
  obtain ⟨hf, hg⟩ := weighted_integrable hq
  have hf' : Integrable f ((volume : Measure Coordinate).prod volume) := hf
  have hg' : Integrable g ((volume : Measure Coordinate).prod volume) := hg
  have hU' : Integrable (s.utility c) ((volume : Measure Coordinate).prod volume) := hU
  have right : (fun b : Coordinate => s.utility c (1,b)) = fun b =>
      (∫ x : Coordinate, f (x,b)) + ∫ x : Coordinate, s.utility c (x,b) := by
    funext b
    have H := s.first_edge hi b
    dsimp [f]
    linarith
  have top : (fun a : Coordinate => s.utility c (a,1)) = fun a =>
      (∫ y : Coordinate, g (a,y)) + ∫ y : Coordinate, s.utility c (a,y) := by
    funext a
    have H := s.second_edge hi a
    dsimp [g]
    linarith
  change (∫ y : Bid, f y + g y - s.utility c y) = _
  have hsum : Integrable (fun y => f y + g y) volume := hf'.add hg'
  have hfv : Integrable f volume := hf
  have hgv : Integrable g volume := hg
  rw [integral_sub hsum hU, integral_add hfv hgv, right, top,
    integral_add hf'.integral_prod_right hU'.integral_prod_right,
    integral_add hg'.integral_prod_left hU'.integral_prod_left,
    ← integral_prod_symm f hf', ← integral_prod_symm _ hU',
    ← integral_prod g hg', ← integral_prod _ hU']
  change (∫ y : Bid, f y) + (∫ y : Bid, g y) - (∫ y : Bid, s.utility c y) =
    ((∫ y : Bid, f y) + (∫ y : Bid, s.utility c y)) +
    ((∫ y : Bid, g y) + (∫ y : Bid, s.utility c y)) - 3 * ∫ y : Bid, s.utility c y
  ring

def boundaryRevenue (s : BidderSlice) (c : ℝ) : ℝ :=
  (∫ b : Coordinate, s.utility c (1,b)) + (∫ a : Coordinate, s.utility c (a,1))
    - 3 * ∫ y : Bid, s.utility c y

def sales (s : BidderSlice) : ℝ := ∫ y : Bid, (s.alloc y).1 + (s.alloc y).2

theorem payment_identity (s : BidderSlice) {c : ℝ} (hi : s.IC c)
    (hq : Measurable s.alloc) (ht : Integrable s.pay volume) :
    (∫ y : Bid, s.pay y) = c * s.sales + s.boundaryRevenue c := by
  let q := fun y : Bid => (s.alloc y).1 + (s.alloc y).2
  let f := fun y : Bid => (y.1:ℝ)*(s.alloc y).1 + (y.2:ℝ)*(s.alloc y).2
  have hq' : Integrable q volume := by
    apply (integrable_const (2:ℝ)).mono' (by dsimp [q]; fun_prop)
    filter_upwards with y
    dsimp [q]
    rw [abs_of_nonneg (add_nonneg (s.range₁ y).1 (s.range₂ y).1)]
    linarith [(s.range₁ y).2, (s.range₂ y).2]
  obtain ⟨hf₁, hf₂⟩ := weighted_integrable hq
  have hf : Integrable f volume := hf₁.add hf₂
  have hv : s.utility c = fun y => c*q y + f y - s.pay y := by
    funext y
    dsimp [utility, valuation, f, q]
    ring
  have hu : Integrable (s.utility c) volume := by
    rw [hv]
    exact ((hq'.const_mul c).add hf).sub ht
  have hpay : s.pay = fun y => c*q y + (f y - s.utility c y) := by
    funext y
    rw [hv]
    dsimp
    ring
  have hid : (∫ y : Bid, f y - s.utility c y) = s.boundaryRevenue c :=
    s.square_identity hi hq hu
  rw [hpay, integral_add (hq'.const_mul c) (show Integrable (fun y => f y - s.utility c y) volume from hf.sub hu),
    integral_const_mul, hid]
  rfl

end BidderSlice

/-- Revenue identity for the actual model: integrate both edge-minus-area functionals,
adding the shift times the expected number of items allocated to each bidder. -/
theorem Mechanism.revenue_identity (M : Mechanism) {c : ℝ} (hr : M.Regular)
    (hf : M.Feasible) (hd : M.DSIC c) :
    M.revenue =
      (∫ z : Bid, c * (M.slice₁ hf z).sales + (M.slice₁ hf z).boundaryRevenue c) +
      (∫ y : Bid, c * (M.slice₂ hf y).sales + (M.slice₂ hf y).boundaryRevenue c) := by
  obtain ⟨hq₁,hq₂,_,_,ht₁,ht₂⟩ := hr
  have h₁ : Integrable M.t₁ ((volume : Measure Bid).prod volume) := ht₁
  have h₂ : Integrable M.t₂ ((volume : Measure Bid).prod volume) := ht₂
  unfold Mechanism.revenue
  rw [integral_add ht₁ ht₂]
  congr 1
  · change (∫ p, M.t₁ p ∂(volume : Measure Bid).prod volume) = _
    rw [integral_prod_symm M.t₁ h₁]
    apply integral_congr_ae
    filter_upwards [h₁.prod_left_ae] with z hz
    exact (M.slice₁ hf z).payment_identity (M.slice₁_ic hf hd z)
      (hq₁.comp (measurable_id.prodMk measurable_const)) hz
  · change (∫ p, M.t₂ p ∂(volume : Measure Bid).prod volume) = _
    rw [integral_prod M.t₂ h₂]
    apply integral_congr_ae
    filter_upwards [h₂.prod_right_ae] with y hy
    exact (M.slice₂ hf y).payment_identity (M.slice₂_ic hf hd y)
      (hq₂.comp (measurable_const.prodMk measurable_id)) hy

end ShiftedAuction
