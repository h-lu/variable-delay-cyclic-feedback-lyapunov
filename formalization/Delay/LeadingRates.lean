module

public import Delay.AdjacentOffsets

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

open scoped Real
open Complex (I)
variable {δ x y : ℝ}

variable {u v : ℂ} {κ g t R : ℝ} {Y H : ℕ → ℝ} {U V : ℕ → ℂ}

variable {θ φ : ℂ} {Z W : ℕ → ℂ} {G : ℕ → ℝ}

/-- Information common to both separated and adjacent frequencies. -/
structure RateLimit (l : ℕ) (d : ℝ) (G Y : ℕ → ℝ) (Z : ℕ → ℂ) (t : ℝ) (v : ℂ) : Prop where
  large : Tendsto Y along atTop
  ratio : Tendsto (fun n => Z n/(Y n:ℂ)) along (𝓝 ((t:ℂ)*I))
  pos : 0 < t
  minor : Tendsto (fun n => feedback d (G n) (Z n)) along (𝓝 v)
  simple : 1-(1-(d:ℂ))*v ≠ 0

namespace RateLimit
variable (h : RateLimit l d G Y Z t v)
include h

theorem imag : Tendsto (fun n => (Z n).im/Y n) along (𝓝 t) := by
  simpa using to_imag h.ratio

theorem positive : ∀ᶠ n in along, 0 < (Z n).im := by
  filter_upwards [h.imag.eventually (lt_mem_nhds h.pos),
    h.large.eventually (eventually_gt_atTop 0)] with n hn hy
  simpa using (lt_div_iff₀ hy).mp hn

theorem nz : ∀ᶠ n in along, Z n ≠ 0 := h.positive.mono fun _ hn he => hn.ne' (by rw [he];rfl)

theorem quotient (hu : Tendsto U along (𝓝 u)) :
    Tendsto (fun n => U n / Z n) along (𝓝 0) := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr h.pos.ne') Complex.I_ne_zero
  have hh := (div_scale h.large hu).div h.ratio hn
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hn.ne')]

theorem slope :
    Tendsto (fun n => rootSlope l d (G n) (Z n)) along (𝓝 (1-(1-(d:ℂ))*v)) := by
  have he := h.quotient ((h.minor.const_mul (l:ℂ)).const_sub ((l:ℂ)+2))
  simpa only [rootSlope,add_zero] using
    ((h.minor.const_mul (1-(d:ℂ))).const_sub 1).add he

theorem rate :
    Tendsto (fun n => gainRate l d (G n) (Z n)) along (𝓝 (v/(1-(1-(d:ℂ))*v))) :=
  h.minor.div h.slope h.simple

theorem good (hz : ∀ᶠ n in along, sparseDet l d C (G n) 0 (Z n) = 0) :
    ∀ᶠ n in along, GoodRoot l d C (G n) (Z n) := by
  filter_upwards [h.nz,hz,h.slope.eventually_ne h.simple] with n hn he hs
  exact ⟨hn,he,hs⟩

end RateLimit

theorem feedback_limit (hκ : Tendsto H along (𝓝 κ))
    {T : ℕ → ℝ} (hθ : Tendsto (fun n => roll (d*T n)) along (𝓝 θ))
    (hu : Tendsto U along (𝓝 u))
    (hr : Tendsto (fun n => placed l B (Y n) (T n) (U n)/Y n) along (𝓝 ((t:ℂ)*I)))
    (ht : 0 < t) :
    Tendsto (fun n => feedback d (scaledGain l d B (Y n) (H n))
      (placed l B (Y n) (T n) (U n))) along
      (𝓝 (κ*θ*Complex.exp (-u*d)/((t:ℂ)*I)^2)) := by
  simp only [placed_feedback]
  exact ((hκ.ofReal.mul hθ).mul (to_exp (hu.neg.mul_const _))).div
    (hr.pow 2) (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero))

theorem adjacent_feedback (hy : Tendsto Y along atTop) (hκ : Tendsto H along (𝓝 κ))
    {T : ℕ → ℝ} (hθ : Tendsto (fun n => roll (d*T n)) along (𝓝 θ))
    (hu : Tendsto U along (𝓝 0))
    (hr : Tendsto (fun n => placed l B (Y n) (T n) (U n)/Y n) along (𝓝 I)) :
    Tendsto (fun n => (Y n:ℂ)*feedback d (scaledGain l d B (Y n) (H n/Y n))
      (placed l B (Y n) (T n) (U n))) along (𝓝 (-(κ:ℂ)*θ)) := by
  have ht := feedback_limit hκ hθ hu (t := 1) (by simpa using hr) one_pos
  simp only [neg_zero,zero_mul,Complex.exp_zero,Complex.ofReal_one,one_mul,Complex.I_sq,
    mul_one,div_neg,div_one,neg_mul] at ht ⊢
  apply ht.congr'
  filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
  have hne := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [placed_feedback,placed_feedback,Complex.ofReal_div]
  field_simp

end Auto

end CyclicDelay
