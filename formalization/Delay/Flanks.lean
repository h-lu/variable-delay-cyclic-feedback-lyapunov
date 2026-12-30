module

public import Delay.ClockLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

variable {K C D a z u v : ℝ} {φ : ℝ → ℝ → ℝ} {f g y : ℝ → ℝ}

/-- A bound at each flank and a mass lower bound force a bounded sample. -/
theorem Flux.between (hf : Flux K φ f) (hg : Continuous g)
    (he : RateEq a z y (fun t => f t*g t)) (ha : a ≤ u) (hu : u < v) (hz : v ≤ z)
    (hd : 0 < D) (hm : D ≤ φ u v) (hc : 0 ≤ C) (hl : |y u| ≤ C) (hr : |y v| ≤ C) :
    ∃ w ∈ Icc u v, |g w| ≤ (C+C+1)*K/D := by
  let B := (C+C+1)*K/D
  have hk := hf.pos
  have hb : 0 ≤ B := by unfold B; positivity
  have h' := he.restrict ha hu.le hz
  have sign (σ : ℝ) (hσ : |σ| = 1) : ∃ w ∈ Icc u v, σ*g w ≤ B := by
    by_contra! hn
    have hi : B*(∫ t in u..v, f t) ≤ σ*(y v - y u) := by
      rw [← h'.integral hu.le,← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_ae_restrict hu.le
        ((hf.range.integrable _ _).const_mul _) ((h'.integrable hu.le).const_mul _)
      change ∀ᵐ r ∂volume.restrict (Icc u v), B*f r ≤ σ*(f r*g r)
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hf.range.2] with r hr
      intro h
      rw [mul_left_comm σ,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hn _ h).le hr.1
    have he' : C+C+1 ≤ B*(∫ t in u..v, f t) := by
      apply le_of_mul_le_mul_right _ hd
      rw [mul_right_comm,show B*D = (C+C+1)*K from div_mul_cancel₀ _ hd.ne',mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm.trans (hf.lower u v hu)) (by positivity)
    have ht := abs_sub (y v) (y u) |>.trans (add_le_add hr hl)
    have hs := le_abs_self (σ*(y v-y u))
    rw [abs_mul,hσ,one_mul] at hs
    linarith
  obtain ⟨s,hs,h₁⟩ := sign 1 abs_one
  obtain ⟨t,ht,h₂⟩ := sign (-1) (by simp)
  simp only [neg_one_mul,one_mul] at h₁ h₂
  rcases le_total (-B) (g s) with h|h
  · exact ⟨s,hs,abs_le.mpr ⟨h,h₁⟩⟩
  obtain ⟨w,hw,hw'⟩ := isPreconnected_Icc.intermediate_value hs ht hg.continuousOn
    (show -B ∈ Icc (g s) (g t) from ⟨h,by linarith⟩)
  exact ⟨w,hw,by rw [hw',abs_neg,abs_of_nonneg hb]⟩

end Chain

namespace Asymptotic
open Chain

variable {η : ℕ → Arguments c} {θ : Arguments c} {u v : ℝ}

/-- The lower bound is valid for all enclosing intervals at once. -/
theorem ClockConvergence.mass (h : ClockConvergence η θ)
    (hη : ∀ n, Clocks (η n)) (hθ : Clocks θ) (b : Bounds) (hu : u < v) :
    ∃ D > (0:ℝ), ∀ᶠ n in along, ∀ s t, s ≤ u → v ≤ t →
      D ≤ massFloor (hη n) b (clockSum (η n) s) (clockSum (η n) t) := by
  let F := massFloor hθ b (clockSum θ u) (clockSum θ v)
  have hF : 0 < F := massFloor_pos _ _ (hθ.clockSum_strict hu)
  have hi : ∀ᶠ n in along, ∀ i : Row c,
      F/2 < (aligned (η n) v i - aligned (η n) u i)*b.β := by
    apply eventually_all.mpr
    intro i
    have hh := massFloor_le hθ b (clockSum θ u) (clockSum θ v) i
    rw [hθ.physical_at,hθ.physical_at] at hh
    exact (((h.alignment i |>.at_point v).sub (h.alignment i |>.at_point u)).mul_const b.β).eventually_const_lt ((half_lt_self hF).trans_le hh)
  refine ⟨F/2,by positivity,?_⟩
  filter_upwards [hi] with n hn
  intro s t hs ht
  apply (Finset.le_inf'_iff _ _).mpr
  intro i _
  rw [(hη n).physical_at,(hη n).physical_at]
  exact (hn i).le.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub ((hη n).aligned_mono ht i) ((hη n).aligned_mono hs i)) b.hβ.le)

end Asymptotic

end CyclicDelay
