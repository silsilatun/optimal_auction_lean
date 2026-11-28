module
public import ShiftedAuction.FieldEnvelope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Removing the upper corner from a winner integral. At level s close to
two, the horizontal coordinate runs from s−1 to one. The cut has width 2−s
and the omitted triangle has area of order (2−s)². -/
namespace ShiftedAuction.OuterField
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology

def capLevel (f : ℝ → ℝ → ℝ) (s : ℝ) := ∫ x in s-1..1, f s x
def capBulk (f : ℝ → ℝ → ℝ) (t : ℝ) := ∫ s in t..2, capLevel f s

theorem cap_level_parameter (f : ℝ → ℝ → ℝ) (s : ℝ) :
    (2-s)*(∫ u in (0:ℝ)..1, f s (s-1+(2-s)*u)) = capLevel f s := by
  have H := intervalIntegral.smul_integral_comp_add_mul (f s) (a:=(0:ℝ)) (b:=1) (2-s) (s-1)
  simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,show s-1+(2-s)=1 by ring,capLevel] using H

theorem cap_level_bound {f : ℝ → ℝ → ℝ} {s M : ℝ} (hs : s≤2)
    (h : ∀ x ∈ Icc (s-1) 1, ‖f s x‖≤M) : ‖capLevel f s‖≤M*(2-s) := by
  have ha : s-1≤1 := by linarith
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f s) (a:=s-1) (b:=1)
    (C:=M) (fun x hx => h x (by rw [uIoc_of_le ha] at hx; exact ⟨hx.1.le,hx.2⟩))
  rwa [abs_of_nonneg (sub_nonneg.mpr ha),show 1-(s-1)=2-s by ring] at H

theorem cap_bulk_bound {f : ℝ → ℝ → ℝ} {t M : ℝ} (ht : t<2) (hM : 0≤M)
    (h : ∀ s ∈ Ioo t 2, ∀ x ∈ Icc (s-1) 1, ‖f s x‖≤M) :
    ‖capBulk f t‖≤M*(2-t)^2 := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (f:=capLevel f) (a:=t) (b:=2)
    (C:=M*(2-t)) (by
      intro s hs
      rw [uIoc_of_le ht.le] at hs
      rcases hs.2.eq_or_lt with rfl | hS
      · have htop : capLevel f 2=0 := by norm_num [capLevel]
        rw [htop,norm_zero]
        exact mul_nonneg hM (sub_nonneg.mpr ht.le)
      · exact (cap_level_bound hS.le (h s ⟨hs.1,hS⟩)).trans
          (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM))
  rwa [abs_of_nonneg (sub_nonneg.mpr ht.le),mul_assoc,← sq] at H

theorem cap_vanishes {f : ℝ → ℝ → ℝ} {a M : ℝ} (ha : a<2) (hM : 0≤M)
    (h : ∀ s ∈ Ioo a 2, ∀ x ∈ Icc (s-1) 1, ‖f s x‖≤M) :
    Tendsto (capLevel f) (𝓝[<] 2) (𝓝 0) ∧ Tendsto (capBulk f) (𝓝[<] 2) (𝓝 0) := by
  have lo : ∀ᶠ t in 𝓝[<] (2:ℝ), a<t := (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ t in 𝓝[<] (2:ℝ), t<2 := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => 2-t) (𝓝[<] 2) (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun t : ℝ => 2-t) (𝓝[<] 2) (𝓝 (2-2)))
  constructor
  · apply squeeze_zero_norm' (a:=fun t => M*(2-t))
    · filter_upwards [lo,hi] with t hL hR
      exact cap_level_bound hR.le (h t ⟨hL,hR⟩)
    · simpa using ht.const_mul M
  · apply squeeze_zero_norm' (a:=fun t => M*(2-t)^2)
    · filter_upwards [lo,hi] with t hL hR
      exact cap_bulk_bound hR hM (fun s hs => h s ⟨hL.trans hs.1,hs.2⟩)
    · simpa using (ht.pow 2).const_mul M

private theorem test_bound {v : ℝ × ℝ → ℝ} (hv : LocallyLipschitz v) :
    ∃ B : ℝ, 0≤B ∧ ∀ q : ℝ×ℝ, q.1∈Icc 0 1 → q.2∈Icc 0 1 →
      ‖v q‖≤B ∧ ‖deriv (fun t => v (t,q.2)) q.1‖≤B ∧ ‖deriv (fun t => v (q.1,t)) q.2‖≤B := by
  let D := Icc (-1:ℝ) 2
  have hD : IsCompact (D ×ˢ D) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hD hv.locallyLipschitzOn
  obtain ⟨m,hm⟩ := hD.bddAbove_image hv.continuous.norm.continuousOn
  refine ⟨max (K:ℝ) m,K.coe_nonneg.trans (le_max_left ..),?_⟩
  intro q h₁ h₂
  have h₁' : q.1∈D := ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  have h₂' : q.2∈D := ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
  refine ⟨(hm (mem_image_of_mem _ (show q∈D ×ˢ D from ⟨h₁',h₂'⟩))).trans (le_max_right ..),?_,?_⟩
  · have hmap : MapsTo (fun t => (t,q.2)) D (D ×ˢ D) := fun _ ht => ⟨ht,h₂'⟩
    have H : LipschitzOnWith K (fun t => v (t,q.2)) D := by
      simpa only [mul_one,Function.comp_def] using hK.comp (LipschitzWith.prodMk_right q.2).lipschitzOnWith hmap
    exact (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (by linarith [h₁.1]) (by linarith [h₁.2])) H).trans (le_max_left ..)
  · have hmap : MapsTo (Prod.mk q.1) D (D ×ˢ D) := fun _ ht => ⟨h₁',ht⟩
    have H : LipschitzOnWith K (fun t => v (q.1,t)) D := by
      simpa only [mul_one,Function.comp_def] using hK.comp (LipschitzWith.prodMk_left q.1).lipschitzOnWith hmap
    exact (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (by linarith [h₂.1]) (by linarith [h₂.2])) H).trans (le_max_left ..)

def winnerCapEdge (w : ℝ → ℝ) (l : ℝ × ℝ) (v : ℝ × ℝ → ℝ) (s x : ℝ) :=
  let h := (x,s-x)
  ((field w h l).1+(field w h l).2)*v h

def winnerCapBulk (w : ℝ → ℝ) (l : ℝ × ℝ) (v : ℝ × ℝ → ℝ) (s x : ℝ) :=
  let h := (x,s-x)
  (field w h l).1*deriv (fun t => v (t,h.2)) h.1 +
  (field w h l).2*deriv (fun t => v (h.1,t)) h.2 + 3*v h

theorem physical_cap_vanishes (w : ℝ → ℝ) (l : ℝ × ℝ) (hl : sumValue l<2)
    (l₁ : l.1≤1) (l₂ : l.2≤1) {v : ℝ × ℝ → ℝ} (hv : LocallyLipschitz v) :
    Tendsto (capLevel (winnerCapEdge w l v)) (𝓝[<] 2) (𝓝 0) ∧
      Tendsto (capBulk (winnerCapBulk w l v)) (𝓝[<] 2) (𝓝 0) := by
  obtain ⟨B,hB,hvB⟩ := test_bound hv
  let a := max (5/3:ℝ) (sumValue l)
  have ha : a<2 := max_lt (by norm_num) hl
  have H (s : ℝ) (hs : s∈Ioo a 2) (x : ℝ) (hx : x∈Icc (s-1) 1) :
      ‖winnerCapEdge w l v s x‖≤16*B ∧ ‖winnerCapBulk w l v s x‖≤19*B := by
    have ht := (le_max_left (5/3:ℝ) (sumValue l)).trans_lt hs.1
    have hL := (le_max_right (5/3:ℝ) (sumValue l)).trans_lt hs.1
    let q := (x,s-x)
    have h₁ : q.1∈Icc 0 1 := ⟨by dsimp [q]; linarith [hx.1],hx.2⟩
    have h₂ : q.2∈Icc 0 1 := ⟨by dsimp [q]; linarith [hx.2],by dsimp [q]; linarith [hx.1]⟩
    have he : sumValue q=s := by simp [q,sumValue]
    have hF := high_norm_le w (show 1<sumValue q by rw [he]; linarith) (by rw [he]; exact hs.2)
      (by rw [he]; exact hL.le) h₁ h₂ l₁ l₂
    rw [Prod.norm_def,max_le_iff] at hF
    obtain ⟨hV,hX,hY⟩ := hvB q h₁ h₂
    have mult {u z : ℝ} (hu : ‖u‖≤8) (hz : ‖z‖≤B) : ‖u*z‖≤8*B := by
      rw [norm_mul]; exact mul_le_mul hu hz (norm_nonneg _) (by norm_num)
    constructor
    · change ‖(_+_)*v q‖≤_
      rw [add_mul]
      linarith only [(norm_add_le _ _).trans (add_le_add (mult hF.1 hV) (mult hF.2 hV))]
    · change ‖_+_+3*v q‖≤_
      have H₀ := (norm_add_le _ _).trans (add_le_add (mult hF.1 hX) (mult hF.2 hY))
      have H₁ : ‖3*v q‖≤3*B := by
        calc ‖3*v q‖ = 3*‖v q‖ := by rw [norm_mul]; norm_num
             _ ≤ 3*B := mul_le_mul_of_nonneg_left hV (by norm_num)
      linarith only [(norm_add_le _ _).trans (add_le_add H₀ H₁)]
  exact ⟨(cap_vanishes ha (by positivity : 0≤16*B) (fun s hs x hx => (H s hs x hx).1)).1,
    (cap_vanishes ha (by positivity : 0≤19*B) (fun s hs x hx => (H s hs x hx).2)).2⟩

end
end
end ShiftedAuction.OuterField
