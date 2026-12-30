module

public import Delay.PathCompact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- Additive slack is homogeneous when scaled by the history norm. -/
def Relaxed (φ : History c) (K ρ : ℝ) :=
  ∀ θ ψ : Window c, ‖φ θ - φ ψ‖ ≤ (K*|θ.val-ψ.val|+ρ)*‖φ‖

def holdPast (x : Curve c) (s : ℝ) : Curve c :=
  ⟨fun v => x (max v (s-c.r)),x.continuous.comp (continuous_id.max continuous_const)⟩

variable {F : Law c} {x : Curve c} {s t R u v K B ρ : ℝ}

theorem holdPast_history (x : Curve c) (hs : s ≤ t) :
    segment (holdPast x s) t = segment x t := by
  apply ContinuousMap.ext
  intro θ
  change x (max (t+θ.val) (s-c.r)) = x _
  rw [max_eq_left (by linarith [θ.property.1])]

theorem holdPast_forward (h : Forward (Solves F) x s) :
    Forward (Solves F) (holdPast x s) s :=
  fun _ ht => (h _ ht).congr_segment fun _ hu => holdPast_history x hu.1

theorem Relaxed.past (h : Relaxed (segment x 0) K ρ) (hk : 0 ≤ K)
    (hu : u ≤ 0) (hv : v ≤ 0) :
    ‖holdPast x 0 u-holdPast x 0 v‖ ≤ (K*|u-v|+ρ)*‖segment x 0‖ := by
  let w (t : ℝ) (ht : t ≤ 0) : Window c :=
    ⟨max t (-c.r),le_max_right _ _,max_le ht (neg_nonpos.mpr c.hr.le)⟩
  have he (t : ℝ) (ht : t ≤ 0) : holdPast x 0 t = segment x 0 (w t ht) := by
    simp [holdPast,segment,w]
  rw [he u hu,he v hv]
  exact (h _ _).trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hk) le_rfl)
      (norm_nonneg _))

theorem holdPast_past (x : Curve c) (ht : t ≤ 0) :
    ‖holdPast x 0 t‖ ≤ ‖segment x 0‖ := by
  let w : Window c := ⟨max t (-c.r),le_max_right _ _,max_le ht (neg_nonpos.mpr c.hr.le)⟩
  have he : holdPast x 0 t = segment x 0 w := by simp [holdPast,segment,w]
  rw [he]
  exact (segment x 0).norm_coe_le_norm _

def grow (K R : ℝ) := 2*Real.exp (2*K*R)

theorem grow_pos (K R : ℝ) : 0 < grow K R := by unfold grow; positivity

theorem LawBounds.grow (h : LawBounds F K) (hx : Solves F x s t) (hl : t-s ≤ R) :
    ‖segment x t‖ ≤ CyclicDelay.grow K R * ‖segment x s‖ := by
  apply (h.segment_bound hx).trans
  unfold CyclicDelay.grow growthWeight
  rw [max_eq_right hx.1]
  have := h.pos
  gcongr

namespace Asymptotic

variable {p : Parameters} {d : Trial c p}

theorem held_regular (hr : 0 < R) (hk : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hf : Forward d.run x 0) (h : Relaxed (segment x 0) K ρ) (he : ‖segment x 0‖ = 1) :
    let G := grow (4*p.bounds.M) R
    (∀ t ∈ Icc (-R) R, ‖holdPast x 0 t‖ ≤ max 1 G) ∧
    ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
      ‖holdPast x 0 s-holdPast x 0 t‖ ≤ max K (4*p.bounds.M*G)*|s-t|+ρ := by
  let G := grow (4*p.bounds.M) R
  let H := max K (4*p.bounds.M*G)
  have hg (u : ℝ) (hu : u ∈ Icc 0 R) : ‖segment (holdPast x 0) u‖ ≤ G := by
    rw [holdPast_history x hu.1]
    simpa only [he,mul_one] using d.law_bounds.grow (hf u hu.1)
      (show u-0 ≤ R by simpa using hu.2)
  have h₁ (u v : ℝ) (hu : u ≤ 0) (hv : v ≤ 0) :
      ‖holdPast x 0 u-holdPast x 0 v‖ ≤ H*|u-v|+ρ := by
    have hh := h.past hk hu hv
    rw [he,mul_one] at hh
    exact hh.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) le_rfl)
  have h₂ (u v : ℝ) (hu : u ∈ Icc 0 R) (hv : v ∈ Icc 0 R) :
      ‖holdPast x 0 u-holdPast x 0 v‖ ≤ H*|u-v| :=
    (d.law_bounds.increment (holdPast_forward hf R hr.le) hg hu hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  constructor
  · intro u hu
    rcases le_total u 0 with hu'|hu'
    · exact le_max_of_le_left ((holdPast_past x hu').trans_eq he)
    · exact le_max_of_le_right ((norm_now_le _ _).trans (hg _ ⟨hu',hu.2⟩))
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [norm_sub_rev,abs_sub_comm]
    exact this v hv u hu (le_of_not_ge huv)
  rcases le_total v 0 with hv'|hv'
  · exact h₁ _ _ (huv.trans hv') hv'
  rcases le_total 0 u with hu'|hu'
  · exact (h₂ _ _ ⟨hu',hu.2⟩ ⟨hv',hv.2⟩).trans (le_add_of_nonneg_right hρ)
  have hh := (norm_sub_le_norm_sub_add_norm_sub (holdPast x 0 u) (holdPast x 0 0)
    (holdPast x 0 v)).trans (add_le_add (h₁ _ _ hu' le_rfl)
      (h₂ _ _ (left_mem_Icc.mpr hr.le) ⟨hv',hv.2⟩))
  apply hh.trans
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonpos hu',abs_of_nonneg hv',
    abs_of_nonpos (sub_nonpos.mpr huv)]
  change _ ≤ H*_+ρ
  exact le_of_eq (by ring)

theorem start_limit {x : ℕ → Curve c} {d : ℕ → Trial c p} {δ : ℕ → ℝ}
    (hk : 0 ≤ K) (hδ : ∀ n, 0 ≤ δ n) (hδ' : Tendsto δ along (𝓝 0))
    (hf : ∀ n, Forward (d n).run (x n) 0)
    (h : ∀ n, Relaxed (segment (x n) 0) K (δ n)) (he : ∀ n, ‖segment (x n) 0‖ = 1)
    (hd : Tendsto (fun n => (d n).ν) along (𝓝 0)) :
    ∃ η y, Limit d (fun n => holdPast (x n) 0) η y := by
  apply trial_limit _ hδ' hd
  intro R hr
  exact ⟨_,le_max_of_le_left zero_le_one,_,le_max_of_le_left hk,
    Eventually.of_forall fun n => held_regular hr hk (hδ n) (hf n) (h n) (he n)⟩

end Asymptotic

end CyclicDelay
