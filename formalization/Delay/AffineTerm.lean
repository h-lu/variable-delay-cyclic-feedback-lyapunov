module

public import Delay.CubicExpansion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}

open Asymptotic
variable {Q : ℕ → Coeff c} {Z W : ℕ → ℂ}
variable {j : Row c}

theorem affine_lower (hq : ConstantCase b J q) (hz : z.re ≤ 0) (j : Row c) :
    constantTerm q j ≤ ‖affine q j z‖ := by
  apply le_trans _ ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  rw [affine,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]
  linarith [mul_nonpos_of_nonneg_of_nonpos (nonneg_gain hq j) hz]

theorem affine_sq (q : Coeff c) (j : Row c) (z : ℂ) :
    ‖affine q j z‖^2 = (linkGain q j)^2*‖z‖^2 +
      constantTerm q j*(constantTerm q j - 2*linkGain q j*z.re) := by
  simp only [affine,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem affine_compare (hq : ConstantCase b J q) (hj : 0 ≤ constantTerm q j)
    (hz : z.re ≤ 0) (he : w.re = z.re) (hs : ‖z‖ ≤ ‖w‖) :
    ‖affine q j w‖*‖z‖ ≤ ‖affine q j z‖*‖w‖ := by
  have hh := mul_nonpos_of_nonneg_of_nonpos (nonneg_gain hq j) hz
  have hg : 0 ≤ constantTerm q j*(constantTerm q j-2*linkGain q j*z.re) :=
    mul_nonneg hj (by linarith)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,affine_sq,affine_sq,he,add_mul,add_mul]
  have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) hg
  linarith

theorem Deep.affine_positive (hz : Deep η Q Z) (hv : VanishingGains b J Q) (j : Row c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in along, a ≤ ‖affine (Q n) j (Z n)‖ := by
  obtain ⟨a,ha,hh⟩ := hv.term j
  refine ⟨_,half_pos ha,?_⟩
  filter_upwards [hh.eventually_const_lt (half_lt_self ha),hz.far.eventually (eventually_le_atBot 0)]
    with n hn hw using hn.le.trans (affine_lower (hv.bounds n) hw j)

theorem Deep.affine_ratio (hz : Deep η Q Z) (hv : VanishingGains b J Q)
    (j : Row c) (hw : Tendsto W along (𝓝 w)) :
    Tendsto (fun n => affine (Q n) j (Z n+W n) / affine (Q n) j (Z n)) along (𝓝 1) := by
  obtain ⟨a,ha,hh⟩ := hz.affine_positive hv j
  have ht := ((hv.gain j).ofReal.mul hw).norm.div_const a
  rw [Complex.ofReal_zero,zero_mul,norm_zero,zero_div] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hh] with n hn
  have he : affine (Q n) j (Z n) ≠ 0 := norm_pos_iff.mp (ha.trans_le hn)
  rw [div_sub_one he,show affine (Q n) j (Z n+W n)-affine (Q n) j (Z n) =
    (linkGain (Q n) j:ℂ)*W n by unfold affine;ring,norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ha hn

theorem Cubic.modulus (h : Cubic η j) (hq : ConstantCase b J q)
    (hz : Characteristic q η z) (hn : z ≠ 0) :
    ‖affine q j z‖ = modulusP q j z * ‖z‖^c.m * Real.exp (z.re*totalDelay η) := by
  rw [modulusP,norm_div,norm_pow,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),
    h.root hq hz,norm_mul,exp_norm,Complex.neg_re,mul_assoc,← Real.exp_add,
    neg_mul,neg_add_cancel,Real.exp_zero,mul_one]

theorem anchor_modulus (η : Arguments c) (z : ℂ) :
    ‖anchor η z‖^c.m = ‖z‖^c.m * Real.exp (z.re*totalDelay η) := by
  rw [anchor,norm_mul,mul_pow,← norm_pow (stretch η z),stretch_power,exp_norm]

end Auto

end CyclicDelay
