module

public import Delay.PoleZeros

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

structure Approach (l : ℕ) (ρ : ℂ) (B : ℝ) (X Y : ℕ → ℝ) (f : ℕ → PairVars) : Prop where
  left : ρ.re < 0
  pos : 0 < B
  dim : 0 < l
  slowLarge : Tendsto X along atTop
  fastLarge : Tendsto Y along atTop
  distant : Tendsto (fun n => X n/Y n) along (𝓝 0)
  freq : ∀ n, roll (Y n) = -1
  balance : Tendsto (fun n => fastFactor l ρ B (X n) (Y n)) along (𝓝 1)
  offset : Tendsto f along (𝓝 0)

namespace Approach
variable (h : Approach l ρ B X Y f)
include h

theorem moving_lim : Tendsto (fun n => moving ρ (f n)) along (𝓝 0) := by
  unfold moving correction
  split_ifs
  · simpa only [Prod.fst_zero,Complex.zero_re,Complex.ofReal_zero] using
      (to_real h.offset.fst_nhds).ofReal
  simpa only [Prod.fst_zero,Prod.snd_zero,Complex.zero_re,Complex.ofReal_zero,zero_mul,
    add_zero] using (to_real h.offset.fst_nhds).ofReal.add
      (h.offset.snd_nhds.fst_nhds.ofReal.mul_const I)

theorem q_lim : Tendsto (fun n => q (f n) (X n)) along (𝓝 1) := by
  simpa only [q,zero_mul,add_zero] using ((inv_scale h.slowLarge).mul
    h.offset.snd_nhds.snd_nhds).const_add 1

theorem gain_pos : ∀ᶠ n in along, 0 < gain l B (X n) (f n) := by
  filter_upwards [h.slowLarge.eventually (eventually_gt_atTop 0),
    h.q_lim.eventually (lt_mem_nhds one_pos)] with n hx hq
  exact mul_pos (div_pos h.pos (pow_pos hx _)) hq

theorem gain_zero : Tendsto (fun n => gain l B (X n) (f n)) along (𝓝 0) := by
  simpa only [gain,zero_mul,Function.comp_def] using
    (((tendsto_pow_atTop h.dim.ne').comp h.slowLarge).const_div_atTop B).mul h.q_lim

theorem low_norm :
    Tendsto (fun n => lowRatio ρ (f n) (X n)⁻¹) along (𝓝 ρ) := by
  simpa only [lowRatio,Complex.ofReal_zero,zero_mul,add_zero] using
    ((inv_scale h.slowLarge).ofReal.mul h.moving_lim).const_add ρ

theorem low_limit :
    Tendsto (fun n => low ρ (f n) (X n)/X n) along (𝓝 ρ) := by
  apply h.low_norm.congr'
  filter_upwards [h.slowLarge.eventually (eventually_gt_atTop 0)] with n hn
  exact (low_eq hn ρ (f n)).symm

theorem high_norm :
    Tendsto (fun n => highRatio ρ (f n) (X n)⁻¹ (X n/Y n)) along (𝓝 I) := by
  simpa only [highRatio,Complex.ofReal_div,Complex.ofReal_zero,zero_mul,add_zero] using
    (h.distant.ofReal.mul (((inv_scale h.slowLarge).ofReal.mul h.offset.fst_nhds).const_add
      (ρ.re:ℂ))).const_add I

theorem high_limit :
    Tendsto (fun n => high ρ (f n) (X n) (Y n)/Y n) along (𝓝 I) := by
  apply h.high_norm.congr'
  filter_upwards [h.slowLarge.eventually (eventually_gt_atTop 0),
    h.fastLarge.eventually (eventually_gt_atTop 0)] with n hx hy
  exact (high_eq hx hy ρ (f n)).symm

theorem far : Tendsto (fun n => (low ρ (f n) (X n)).re) along atBot := by
  have hh := tendsto_neg_atTop_atBot.comp
    (h.slowLarge.atTop_mul_const (neg_pos.mpr h.left))
  simpa only [low,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Function.comp_def,mul_neg,neg_neg] using
    hh.atBot_add (to_real h.moving_lim)

theorem slow_part :
    Tendsto (fun n => (X n:ℂ)*part l B (X n) (low ρ (f n) (X n))) along (𝓝 0) := by
  have hh := ((h.low_norm.pow 2).mul
    (slowFactor_lim h.left h.slowLarge l B)).mul (to_exp h.moving_lim)
  rw [mul_zero,zero_mul] at hh
  apply hh.congr'
  filter_upwards [h.slowLarge.eventually (eventually_gt_atTop 0)] with n hx
  rw [part_low hx,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem fast_part :
    Tendsto (fun n => part l B (X n) (high ρ (f n) (X n) (Y n))) along (𝓝 1) := by
  have hh := (h.high_norm.pow 2).mul
    (h.balance.ofReal.neg.mul (to_exp h.offset.fst_nhds))
  simp only [Prod.fst_zero,Complex.exp_zero,Complex.ofReal_one,Complex.I_sq,
    mul_one,neg_mul_neg] at hh
  apply hh.congr'
  filter_upwards [h.slowLarge.eventually (eventually_gt_atTop 0),
    h.fastLarge.eventually (eventually_gt_atTop 0)] with n hx hy
  exact (part_high hx hy (h.freq n) _ _ _ _).symm

theorem fast_rate :
    RateLimit l 1 (fun n => gain l B (X n) (f n)) Y
      (fun n => high ρ (f n) (X n) (Y n)) 1 1 := by
  refine ⟨h.fastLarge,by simpa using h.high_limit,one_pos,?_,by simp⟩
  have hh := h.q_lim.ofReal.div h.fast_part one_ne_zero
  rw [Complex.ofReal_one,div_one] at hh
  apply hh.congr'
  filter_upwards [h.slowLarge.eventually (eventually_gt_atTop 0)] with n hn
  exact (part_feedback hn h.pos _ _ _).symm

end Approach
end Pole
end Auto

end CyclicDelay
