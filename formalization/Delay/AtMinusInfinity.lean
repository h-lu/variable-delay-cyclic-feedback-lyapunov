module

public import Delay.PastLaplace
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Polynomial Asymptotics Bornology
variable {g f : ℂ → ℂ} {a b : ℂ} {p q : Polynomial ℂ} {d : ℝ}

theorem norm_real_top : Tendsto (fun t : ℝ => ‖(t:ℂ)‖) atTop atTop := by
  apply tendsto_id.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [Real.norm_of_nonneg ht]

theorem translated_top (z : ℂ) : Tendsto (fun t : ℝ => z - t) atTop (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [norm_real_top.eventually (eventually_ge_atTop (C+‖z‖))] with t ht
  rw [norm_sub_rev]
  exact (by linarith : C ≤ ‖(t:ℂ)‖ - ‖z‖).trans (norm_sub_norm_le _ _)

theorem translated_ratio (z : ℂ) :
    Tendsto (fun t : ℝ => (z-t)/(-(t:ℂ))) atTop (𝓝 1) := by
  have hi := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp norm_real_top))
  have hh := (tendsto_const_nhds (x := (1:ℂ))).sub (hi.const_mul z)
  simp only [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have h : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [Function.comp_apply]
  field_simp
  ring

theorem translated_polynomial (p : Polynomial ℂ) (z : ℂ) :
    Tendsto (fun t : ℝ => p.eval (z-t) / (-(t:ℂ))^p.natDegree) atTop (𝓝 p.leadingCoeff) := by
  have he := (isEquivalent_cobounded_leading_monomial (P := p)).comp_tendsto (translated_top z)
  apply (he.div (IsEquivalent.refl (u := fun t : ℝ => (-(t:ℂ))^p.natDegree))).symm.tendsto_nhds
  simpa only [Pi.div_def,Function.comp_def,one_pow,mul_one,div_pow,← mul_div_assoc]
    using ((translated_ratio z).pow p.natDegree).const_mul p.leadingCoeff

def FlatAtLeft (g : ℂ → ℂ) := ∀ (z : ℂ) (k : ℕ),
  Tendsto (fun t : ℝ => (-(t:ℂ))^k * g (z-t)) atTop (𝓝 0)

theorem flat_zero : FlatAtLeft (fun _ => 0) := by intro z k; simp

namespace FlatAtLeft

theorem zero (h : FlatAtLeft f) (z : ℂ) :
    Tendsto (fun t : ℝ => f (z-t)) atTop (𝓝 0) := by simpa using h z 0

theorem add (h : FlatAtLeft f) (k : FlatAtLeft g) : FlatAtLeft (fun z => f z + g z) := by
  intro z n
  simpa only [mul_add,add_zero] using (h z n).add (k z n)

theorem mul (h : FlatAtLeft f) (k : FlatAtLeft g) : FlatAtLeft (fun z => f z * g z) := by
  intro z n
  simpa only [mul_assoc,mul_zero] using (h z n).mul (k.zero z)

theorem poly (h : FlatAtLeft f) (p : Polynomial ℂ) :
    FlatAtLeft (fun z => f z * p.eval z) := by
  intro z n
  have he := (h z (n+p.natDegree)).mul (translated_polynomial p z)
  rw [zero_mul] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [pow_add,← mul_div_assoc,div_eq_iff (pow_ne_zero _ (neg_ne_zero.mpr hn))]
  ring

theorem exp (hd : 0 < d) : FlatAtLeft (fun z => Complex.exp (z*d)) := by
  intro z n
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n d hd).mul_const (Real.exp (z.re*d))
  rw [zero_mul] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply he.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht,exp_norm,Complex.sub_re,
    Complex.ofReal_re,Real.rpow_natCast,mul_assoc,← Real.exp_add]
  ring_nf

end FlatAtLeft
end Auto

end CyclicDelay
