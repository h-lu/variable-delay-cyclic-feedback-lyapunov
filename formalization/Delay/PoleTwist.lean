module

public import Delay.PoleSlope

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

namespace Pole
variable {ρ : ℂ} {X : ℕ → ℝ} {f : ℕ → PairVars}

namespace SlowRate
variable (h : SlowRate l G X Z ρ) (k : RateLimit l 1 G Y W 1 1)
include h

theorem small_im (hd : Tendsto (fun n => X n/Y n) along (𝓝 0)) :
    Tendsto (fun n => (Z n).im/Y n) along (𝓝 0) := by
  have hh := (to_imag h.shape).mul hd
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [h.large.eventually (eventually_ne_atTop 0)] with n hn
  rw [Complex.div_ofReal_im,div_mul_div_cancel₀ hn]

include k

theorem ordered_im (hd : Tendsto (fun n => X n/Y n) along (𝓝 0)) :
    ∀ᶠ n in along, (Z n).im < (W n).im := by
  filter_upwards [(h.small_im hd).eventually_lt k.imag zero_lt_one,
    k.large.eventually (eventually_gt_atTop 0)] with n hn hy
  exact (div_lt_div_iff_of_pos_right hy).mp hn

theorem high_diag : Tendsto (fun n => diagRate l 1 (G n) (W n)) along (𝓝 0) := by
  have hh := k.quotient (k.rate.const_mul (l:ℂ))
  simpa only [diagRate_posdim h.dim] using hh

theorem high_gain : Tendsto (fun n => gainRate l 1 (G n) (W n)/X n) along (𝓝 0) :=
  div_scale h.large k.rate

theorem gain_difference :
    Tendsto (fun n => (gainRate l 1 (G n) (W n)-gainRate l 1 (G n) (Z n)).re/X n)
      along (𝓝 (ρ.re/l)) := by
  have hh := to_real ((h.high_gain k).sub h.gain_lim)
  have he : ρ / -(l:ℂ) = -(ρ / (↑(l:ℝ):ℂ)) := by push_cast;rw [div_neg]
  simpa only [Complex.sub_re,Complex.div_ofReal_re,he,Complex.zero_re,Complex.neg_re,
    zero_sub,neg_neg,sub_div] using hh

theorem twist_lim (hd : Tendsto (fun n => X n/Y n) along (𝓝 0)) :
    Tendsto (fun n => pairTwist l 1 (G n) (Z n) (W n)/X n/Y n)
      along (𝓝 (ρ.im/l)) := by
  have h₀ := h.small_im hd
  have h₁ := h.high_diag k
  have h₂ := h.high_gain k
  have ht := ((h.gain_difference k).mul
    ((k.imag.mul (to_imag h.diag_lim)).sub (h₀.mul (to_imag h₁)))).sub
    ((to_real (h₁.sub h.diag_lim)).mul
      ((k.imag.mul (to_imag h.gain_lim)).sub (h₀.mul (to_imag h₂))))
  have he : ρ / -(l:ℂ) = -(ρ / (↑(l:ℝ):ℂ)) := by push_cast;rw [div_neg]
  simp only [he,Complex.sub_re,Complex.neg_im,Complex.one_re,Complex.one_im,
    Complex.zero_im,Complex.div_ofReal_im,one_mul,mul_zero,sub_zero,
    zero_sub,neg_neg,neg_zero] at ht
  apply ht.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),
    k.large.eventually (eventually_gt_atTop 0)] with n hx hy
  simp only [pairTwist,twist,turnRate,Complex.sub_re]
  field_simp

theorem pairs (hd : Tendsto (fun n => X n/Y n) along (𝓝 0))
    (he : ∀ᶠ n in along, sparseDet l 1 C (G n) 0 (Z n) = 0 ∧
      sparseDet l 1 C (G n) 0 (W n) = 0)
    (hr : ∀ᶠ n in along, (Z n).re = (W n).re)
    (hi : 0 ≤ ρ.im) (hz : ρ.im = 0 → ∀ n, (Z n).im = 0) :
    ∀ᶠ n in along, GoodPair l 1 C (G n) (Z n) (W n) := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast h.dim
  have hg := (h.gain_difference k).eventually_ne (div_neg_of_neg_of_pos h.left hp).ne
  have hh : ∀ᶠ n in along, (Z n).im = 0 ∨
      0 < (Z n).im ∧ pairTwist l 1 (G n) (Z n) (W n) ≠ 0 := by
    rcases hi.eq_or_lt with hx|hx
    · exact Eventually.of_forall fun n => .inl (hz hx.symm n)
    filter_upwards [(to_imag h.shape).eventually (lt_mem_nhds hx),
      h.large.eventually (eventually_gt_atTop 0),
      (h.twist_lim k hd).eventually_ne (div_pos hx hp).ne'] with n hn hx ht
    rw [Complex.div_ofReal_im] at hn
    exact .inr ⟨by simpa using (lt_div_iff₀ hx).mp hn,
      fun e => ht (by rw [e,zero_div,zero_div])⟩
  filter_upwards [h.good (he.mono fun _ hh => hh.1),k.good (he.mono fun _ hh => hh.2),
    hr,h.ordered_im k hd,hg,hh] with n h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₆.elim (fun e => e.ge) (fun e => e.1.le),h₄,
    fun _ => ⟨rfl,fun e => h₅ (by rw [e,zero_div])⟩,
    fun e => (h₆.resolve_left e.ne').2⟩

end SlowRate
end Pole
end Auto

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

open scoped Real
open Complex (I)
variable {δ x y : ℝ}

variable {u v : ℂ} {κ g t R : ℝ} {Y H : ℕ → ℝ} {U V : ℕ → ℂ}

variable {θ φ : ℂ} {Z W : ℕ → ℂ} {G : ℕ → ℝ}

namespace Pole
variable {ρ : ℂ} {X : ℕ → ℝ} {f : ℕ → PairVars}

theorem abundant (hl : 0 < l) (hr : ρ.re < 0) (hi : 0 ≤ ρ.im)
    (he : ρ^l = -(δ:ℂ)) (hB : 0 < B) :
    Abundant l 1 (δ*B) := by
  let Y := fun n => harmonic n+π
  let X := fun n => slow l ρ B (Y n)
  obtain ⟨f,hf,hu⟩ := solve hl hr hB odd_large δ
  have h : Approach l ρ B X Y f :=
    ⟨hr,hB,hl,slow_large hr odd_large _ _,odd_large,slow_small hr odd_large _ _,
      odd_neg,fastFactor_lim hr odd_large _ hB,hf⟩
  apply abundant_along h.gain_zero h.gain_pos h.far
  apply h.slow_rate.pairs h.fast_rate h.distant _ _ hi
    (fun hh n => real_pole hh _ _)
  · filter_upwards [h.slowLarge.eventually (eventually_gt_atTop 0),
      h.fastLarge.eventually (eventually_gt_atTop 0),hu] with n hx hy hn
    exact unpack hx hy (odd_neg n) hB he _ hn
  exact Eventually.of_forall fun n => same_real _ _ _ _

end Pole
end Auto

end CyclicDelay
