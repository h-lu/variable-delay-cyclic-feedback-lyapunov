module

public import Delay.ExactLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic

/-- Local bounds with an additive modulus defect going to zero. -/
def TightPaths (x : ℕ → Curve c) (δ : ℕ → ℝ) :=
  ∀ R : ℝ, 0 < R → ∃ B ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ n in along,
    (∀ t ∈ Icc (-R) R, ‖x n t‖ ≤ B) ∧
    ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, ‖x n s-x n t‖ ≤ K*|s-t|+δ n

variable {x : ℕ → Curve c} {δ : ℕ → ℝ} {p : Parameters} {d : ℕ → Trial c p}

theorem TightPaths.extract (h : TightPaths x δ) (he : Tendsto δ along (𝓝 0)) :
    ∃ y : Curve c, Paths x y := by
  have hp (t : ℝ) : ∃ z, Tendsto (fun n => x n t) along (𝓝 z) := by
    obtain ⟨B,_,_,_,hb⟩ := h (|t|+1) (by positivity)
    exact bounded_limit (C := B) (hb.mono fun _ hh => hh.1 t (abs_le.mp (lt_add_one _).le))
  choose y hy using hp
  have hi (R : ℝ) (hR : 0 < R) : ContinuousOn y (Icc (-R) R) := by
    obtain ⟨_,_,K,hk,hb⟩ := h R hR
    apply LipschitzOnWith.continuousOn (K := ⟨K,hk⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have hh := le_of_tendsto_of_tendsto ((hy s).sub (hy t)).norm (he.const_add (K*|s-t|))
      (hb.mono fun _ hn => hn.2 s hs t ht)
    rw [dist_eq_norm,Real.dist_eq s t]
    rwa [add_zero] at hh
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun t =>
    (hi (|t|+1) (by positivity)).continuousAt
      (Icc_mem_nhds (abs_lt.mp (lt_add_one |t|)).1 (abs_lt.mp (lt_add_one |t|)).2)
  refine ⟨⟨y,hc⟩,?_⟩
  intro t u hu
  let R := |t|+1
  obtain ⟨_,_,K,_,hb⟩ := h R (by unfold R; positivity)
  have hs : -R < t ∧ t < R := abs_lt.mp (lt_add_one _)
  have ht := hu.eventually (Icc_mem_nhds hs.1 hs.2)
  have hv := ((((hu.const_sub t).abs).const_mul K).add he)
  rw [sub_self,abs_zero,mul_zero,zero_add] at hv
  apply (hy t).congr_dist
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((hb.and ht).mono fun n hn => by
      rw [dist_eq_norm]
      exact hn.1.2 t ⟨hs.1.le,hs.2.le⟩ _ hn.2) hv

theorem trial_limit (h : TightPaths x δ) (he : Tendsto δ along (𝓝 0))
    (hd : Tendsto (fun n => (d n).ν) along (𝓝 0)) :
    ∃ η y, Limit d x η y := by
  obtain ⟨η,hη,hc,_⟩ := clock_limit (f := fun n => (d n).η) fun n => (d n).reg
  obtain ⟨y,hy⟩ := h.extract he
  exact ⟨η,y,hη,hc,hy,hd⟩

theorem evolving_tight (h : ∀ R : ℝ, 0 < R → ∃ B ≥ (0:ℝ), ∀ᶠ n in along,
    (d n).run (x n) (-R) R ∧ ∀ s ∈ Icc (-R) R, ‖segment (x n) s‖ ≤ B) :
    TightPaths x (fun _ => 0) := by
  intro R hR
  obtain ⟨B,hB,h'⟩ := h _ hR
  refine ⟨B,hB,4*p.bounds.M*B,by have := p.bounds.pos; positivity,?_⟩
  filter_upwards [h'] with n hn
  refine ⟨fun t ht => (norm_now_le _ _).trans (hn.2 t ht),?_⟩
  intro s hs t ht
  rw [add_zero]
  exact (d n).law_bounds.increment hn.1 hn.2 hs ht

end Asymptotic

end CyclicDelay
