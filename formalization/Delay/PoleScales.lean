module

public import Delay.HalfBalance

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

def leading (ρ : ℂ) (y : ℝ) := (-2/ρ.re)*Real.log y

def slow (l : ℕ) (ρ : ℂ) (B y : ℝ) :=
  leading ρ y + (Real.log B - l*Real.log (leading ρ y))/ρ.re

def fastFactor (l : ℕ) (ρ : ℂ) (B x y : ℝ) :=
  Real.exp (x*ρ.re)*x^l*y^2/B

def slowFactor (l : ℕ) (ρ : ℂ) (B x : ℝ) :=
  Complex.exp (x*ρ)*(x:ℂ)^(l+3)/B

theorem leading_pos (hρ : ρ.re < 0) : 0 < -2/ρ.re :=
  div_pos_of_neg_of_neg (by norm_num) hρ

theorem leading_large (hρ : ρ.re < 0) (hy : Tendsto Y along atTop) :
    Tendsto (fun n => leading ρ (Y n)) along atTop :=
  (Real.tendsto_log_atTop.comp hy).const_mul_atTop (leading_pos hρ)

theorem slow_leading (hρ : ρ.re < 0) (hy : Tendsto Y along atTop) (l : ℕ) (B : ℝ) :
    Tendsto (fun n => slow l ρ B (Y n)/leading ρ (Y n)) along (𝓝 1) := by
  have ht := leading_large hρ hy
  have he := ((ht.const_div_atTop (Real.log B)).sub
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul (l:ℝ))).div_const ρ.re
  simpa only [slow,add_div,div_right_comm _ ρ.re,sub_div,mul_div_assoc,Function.comp_def,
    id_eq,mul_zero,sub_zero,zero_div,add_zero] using (unit_ratio ht).add he

theorem slow_large (hρ : ρ.re < 0) (hy : Tendsto Y along atTop) (l : ℕ) (B : ℝ) :
    Tendsto (fun n => slow l ρ B (Y n)) along atTop := by
  have ht := leading_large hρ hy
  apply ((slow_leading hρ hy l B).pos_mul_atTop one_pos ht).congr'
  filter_upwards [ht.eventually (eventually_ne_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn

theorem slow_small (hρ : ρ.re < 0) (hy : Tendsto Y along atTop) (l : ℕ) (B : ℝ) :
    Tendsto (fun n => slow l ρ B (Y n)/Y n) along (𝓝 0) := by
  have hh : Tendsto (fun n => leading ρ (Y n)/Y n) along (𝓝 0) := by
    simpa only [leading,mul_div_assoc,Function.comp_def,id_eq,mul_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hy).const_mul (-2/ρ.re)
  have ht := (slow_leading hρ hy l B).mul hh
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [(leading_large hρ hy).eventually (eventually_ne_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn

theorem fastFactor_eq (hρ : ρ.re < 0) (hy : 0 < y) (ht : 0 < leading ρ y)
    (l : ℕ) (hB : 0 < B) :
    fastFactor l ρ B (slow l ρ B y) y = (slow l ρ B y/leading ρ y)^l := by
  have hn := hρ.ne
  have he : slow l ρ B y * ρ.re = Real.log B - l*Real.log (leading ρ y) - 2*Real.log y := by
    rw [slow,add_mul,div_mul_cancel₀ _ hn,show leading ρ y*ρ.re = -2*Real.log y by
      unfold leading; field_simp]
    ring
  rw [fastFactor,he,Real.exp_sub,Real.exp_sub,Real.exp_log hB,Real.exp_nat_mul,
    Real.exp_log ht,show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hy,div_pow]
  field_simp

theorem fastFactor_lim (hρ : ρ.re < 0) (hy : Tendsto Y along atTop) (l : ℕ) (hB : 0 < B) :
    Tendsto (fun n => fastFactor l ρ B (slow l ρ B (Y n)) (Y n)) along (𝓝 1) := by
  have he := (slow_leading hρ hy l B).pow l
  rw [one_pow] at he
  apply he.congr'
  filter_upwards [hy.eventually (eventually_gt_atTop 0),
    (leading_large hρ hy).eventually (eventually_gt_atTop 0)] with n hy ht
  exact (fastFactor_eq hρ hy ht _ hB).symm

theorem slowFactor_lim (hρ : ρ.re < 0) (hx : Tendsto X along atTop) (l : ℕ) (B : ℝ) :
    Tendsto (fun n => slowFactor l ρ B (X n)) along (𝓝 0) := by
  have hp := neg_pos.mpr hρ
  have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (l+3)).comp
    (hx.atTop_mul_const hp)).div_const ((-ρ.re)^(l+3)*‖B‖)
  rw [zero_div] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply he.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  simp only [slowFactor,norm_div,norm_mul,norm_pow,Complex.norm_exp,Complex.norm_real,
    Real.norm_of_nonneg hn.le,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Function.comp_apply,mul_neg,neg_neg]
  rw [← mul_neg,mul_pow]
  field_simp

end Pole
end Auto

end CyclicDelay
