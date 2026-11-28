import ShiftedAuction.SliceLaw
import ShiftedAuction.Reduction
import ShiftedAuction.Main
import ShiftedAuction.SaleWeights

/-! Weak duality for an integrable field with signed losing measures on the two slices. -/
noncomputable section
open MeasureTheory
namespace ShiftedAuction

def unshift (c : ℝ) (v : Allocation) : Allocation := (v.1-c,v.2-c)

/-- The losing functional is supported where the candidate's truthful utility vanishes.
The normalization at the lowest type is proved separately from the candidate's menu. -/
structure SliceCertificate (c : ℝ) (w : Bid → Allocation) (star : BidderSlice) where
  loser : (ℝ × ℝ → ℝ) → ℝ
  law : HasSliceLaw (fun y => unshift c (w y)) loser
  nonpos : LoserNonpos loser
  support : ∀ φ : ℝ × ℝ → ℝ, Continuous φ →
    (∀ y : Bid, star.utility c y = 0 → φ (bidPoint y) = 0) → loser φ = 0

private theorem alloc_dot_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q w : α → Allocation} (hq : Measurable q) (hw : Integrable w μ)
    (hr : ∀ x, (q x).1 ∈ Set.Icc (0:ℝ) 1 ∧ (q x).2 ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun x => dot (q x) (w x)) μ := by
  apply Integrable.add
  · exact hw.fst.bdd_mul hq.fst.aestronglyMeasurable (Filter.Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (hr x).1.1).symm ▸ (hr x).1.2)
  · exact hw.snd.bdd_mul hq.snd.aestronglyMeasurable (Filter.Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (hr x).2.1).symm ▸ (hr x).2.2)

private theorem shifted_integral (s : BidderSlice) (c : ℝ) {w : Bid → Allocation}
    (hq : Measurable s.alloc) (hw : Integrable w volume) :
    c*s.sales + (∫ y : Bid, dot (s.alloc y) (unshift c (w y))) =
      ∫ y : Bid, dot (s.alloc y) (w y) := by
  let n := fun y : Bid => (s.alloc y).1 + (s.alloc y).2
  have hn : Integrable n volume := by
    apply (integrable_const (2:ℝ)).mono' (by dsimp [n]; fun_prop)
    filter_upwards with y
    dsimp [n]
    rw [abs_of_nonneg (add_nonneg (s.range₁ y).1 (s.range₂ y).1)]
    linarith [(s.range₁ y).2,(s.range₂ y).2]
  have hd := alloc_dot_integrable hq hw (fun y => ⟨s.range₁ y,s.range₂ y⟩)
  have h (y : Bid) : dot (s.alloc y) (unshift c (w y)) = dot (s.alloc y) (w y) - c*n y := by
    dsimp [dot,unshift,n]; ring
  simp only [h]
  rw [integral_sub hd (hn.const_mul c), integral_const_mul]
  change c*(∫ y : Bid, n y) + _ = _
  ring

theorem SliceCertificate.compare {c w star} (cert : SliceCertificate c w star)
    (s : BidderSlice) (hi : s.IC c) (hs : star.IC c)
    (hir : 0 ≤ s.utility c (0,0)) (hzero : star.utility c (0,0) = 0)
    (hq : Measurable s.alloc) (hqstar : Measurable star.alloc) (hw : Integrable w volume) :
    c*s.sales + s.boundaryRevenue c - (c*star.sales + star.boundaryRevenue c) ≤
      ∫ y : Bid, dot (s.alloc y) (w y) - dot (star.alloc y) (w y) := by
  have h := s.boundary_le_field hi hir cert.law cert.nonpos
  have hs' := star.boundary_eq_field hs cert.law
  have ht := cert.support (star.ext c) (star.ext_lipschitz hs).continuous
    (fun y hy => (star.ext_at_report hs y).trans hy)
  rw [ht,hzero,add_zero,sub_zero] at hs'
  rw [integral_sub (alloc_dot_integrable hq hw (fun y => ⟨s.range₁ y,s.range₂ y⟩))
    (alloc_dot_integrable hqstar hw (fun y => ⟨star.range₁ y,star.range₂ y⟩)),
    ← shifted_integral s c hq hw, ← shifted_integral star c hqstar hw]
  linarith

private theorem zero_opponent_max (z : Bid) :
    Menu.soldMax ((0,0),z) = Menu.total z ∧ Menu.soldMax (z,(0,0)) = Menu.total z := by
  have hx := z.1.property.1
  have hy := z.2.property.1
  constructor
  · apply le_antisymm _ (Menu.soldScore_le ((0,0),z) .bundle₂)
    change max (max _ _) (max _ _) ≤ _
    refine max_le (max_le ?_ le_rfl) (max_le ?_ ?_) <;>
      norm_num [Menu.soldScore,Menu.total] <;> linarith
  · apply le_antisymm _ (Menu.soldScore_le (z,(0,0)) .bundle₁)
    change max (max _ _) (max _ _) ≤ _
    refine max_le (max_le le_rfl ?_) (max_le ?_ ?_) <;>
      norm_num [Menu.soldScore,Menu.total] <;> linarith

theorem candidate_lowest_utility (c : ℝ) (r : Option ℝ) (z : Bid) :
    (candidate c r).utility₁ c (0,0) ((0,0),z) = 0 ∧
    (candidate c r).utility₂ c (0,0) (z,(0,0)) = 0 := by
  rw [candidate_utility₁ c r ((0,0),z),candidate_utility₂ c r (z,(0,0))]
  cases r <;> simp [Menu.best,Menu.outside,(zero_opponent_max z).1,(zero_opponent_max z).2]

/-- Each geometric hypothesis depends only on the field and the candidate. -/
structure AuctionCertificate (c : ℝ) (r : Option ℝ) (w : BidderWeights) : Prop where
  first_integrable : Integrable w.first volume
  second_integrable : Integrable w.second volume
  first_slice : ∀ᵐ z : Bid, Nonempty (SliceCertificate c (fun y => w.first (y,z))
    ((candidate c r).slice₁ (candidate_feasible c r) z))
  second_slice : ∀ᵐ y : Bid, Nonempty (SliceCertificate c (fun z => w.second (y,z))
    ((candidate c r).slice₂ (candidate_feasible c r) y))

private theorem feasible_ranges {M : Mechanism} (hf : M.Feasible) (p : Profile) :
    ((M.q₁ p).1 ∈ Set.Icc (0:ℝ) 1 ∧ (M.q₁ p).2 ∈ Set.Icc (0:ℝ) 1) ∧
    ((M.q₂ p).1 ∈ Set.Icc (0:ℝ) 1 ∧ (M.q₂ p).2 ∈ Set.Icc (0:ℝ) 1) := by
  obtain ⟨a,b,d,e,f,g⟩ := hf p
  exact ⟨⟨⟨a,by linarith⟩,⟨b,by linarith⟩⟩,⟨⟨d,by linarith⟩,⟨e,by linarith⟩⟩⟩

theorem AuctionCertificate.revenue_le {c r w} (cert : AuctionCertificate c r w)
    {M : Mechanism} (hM : M.Admissible c)
    (hscore : ∀ᵐ p : Profile, w.score M p ≤ w.score (candidate c r) p) :
    M.revenue ≤ (candidate c r).revenue := by
  have hS := candidate_admissible c r
  have h₁ : Integrable w.first ((volume : Measure Bid).prod volume) := cert.first_integrable
  have h₂ : Integrable w.second ((volume : Measure Bid).prod volume) := cert.second_integrable
  apply w.revenue_comparison hM hS
  · exact (alloc_dot_integrable hM.1.1 cert.first_integrable (fun p => (feasible_ranges hM.2.1 p).1)).sub
      (alloc_dot_integrable hS.1.1 cert.first_integrable (fun p => (feasible_ranges hS.2.1 p).1))
  · exact (alloc_dot_integrable hM.1.2.1 cert.second_integrable (fun p => (feasible_ranges hM.2.1 p).2)).sub
      (alloc_dot_integrable hS.1.2.1 cert.second_integrable (fun p => (feasible_ranges hS.2.1 p).2))
  · filter_upwards [cert.first_slice,h₁.prod_left_ae] with z ⟨cz⟩ hz
    exact cz.compare (M.slice₁ hM.2.1 z) (M.slice₁_ic _ hM.2.2.1 z)
      ((candidate c r).slice₁_ic _ hS.2.2.1 z) ((hM.2.2.2 ((0,0),z)).1)
      (candidate_lowest_utility c r z).1 (hM.1.1.comp (measurable_id.prodMk measurable_const))
      (hS.1.1.comp (measurable_id.prodMk measurable_const)) hz
  · filter_upwards [cert.second_slice,h₂.prod_right_ae] with y ⟨cy⟩ hy
    exact cy.compare (M.slice₂ hM.2.1 y) (M.slice₂_ic _ hM.2.2.1 y)
      ((candidate c r).slice₂_ic _ hS.2.2.1 y) ((hM.2.2.2 (y,(0,0))).2)
      (candidate_lowest_utility c r y).2 (hM.1.2.1.comp (measurable_const.prodMk measurable_id))
      (hS.1.2.1.comp (measurable_const.prodMk measurable_id)) hy
  · exact hscore

theorem optimal_of_certificate {c : ℝ} (hc : 0 ≤ c) (r : Option ℝ)
    (S : Bid → Bid → Allocation) (cert : AuctionCertificate c r (saleWeights c r S))
    (hfloor : ∀ᵐ p : Profile, BundleFloor c r S p) : RevenueOptimal c (candidate c r) := by
  refine ⟨candidate_admissible c r, fun M hM => cert.revenue_le hM ?_⟩
  filter_upwards [hfloor] with p hp
  rw [candidate_attains_ceiling hc r S p hp]
  exact BidderWeights.score_le _ hM.2.1 p

end ShiftedAuction
