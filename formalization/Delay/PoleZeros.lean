module

public import Delay.PoleAlgebra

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

theorem polyDiff_conj (l : ℕ) (z w : ℂ) :
    conj (polyDiff l z w) = polyDiff l (conj z) (conj w) := by
  induction l with
  | zero => simp [polyDiff]
  | succ l ih => simp [polyDiff,ih]

theorem true_low (l : ℕ) (ρ : ℂ) (p : PairVars) (B x : ℝ)
    (h : lowEq l ρ (lowRatio ρ p x⁻¹) (slowFactor l ρ B x) (correction p) p = 0) :
    lowEq l ρ (lowRatio ρ p x⁻¹) (slowFactor l ρ B x) (moving ρ p) p = 0 := by
  by_cases he : ρ.im = 0
  · have hr := Complex.conj_eq_iff_im.mpr he
    have hu : conj (moving ρ p) = moving ρ p := by simp [moving,he]
    have hv : conj (lowRatio ρ p x⁻¹) = lowRatio ρ p x⁻¹ := by simp [lowRatio,hu,hr]
    have ha : conj (slowFactor l ρ B x) = slowFactor l ρ B x := by
      simp [slowFactor,← Complex.exp_conj,hr]
    have hq : conj (polyDiff l (lowRatio ρ p x⁻¹) ρ) = polyDiff l (lowRatio ρ p x⁻¹) ρ := by
      rw [polyDiff_conj,hv,hr]
    apply Complex.ext
    · simpa only [lowEq,Complex.sub_re,Complex.mul_re,Complex.conj_eq_iff_im.mp hq,
        moving,ite_eq_left he,correction,Complex.add_re,Complex.I_re,Complex.ofReal_im,
        mul_zero,zero_mul,sub_zero,add_zero] using congrArg Complex.re h
    rw [Complex.zero_im,← Complex.conj_eq_iff_im]
    simp [lowEq,hv,ha,hu,hq,← Complex.exp_conj]
  simpa only [moving,ite_eq_right he] using h

theorem low_zero (hx : 0 < x) (hB : 0 < B) (hρ : ρ^l = -(δ:ℂ)) (p : PairVars)
    (h : lowEq l ρ (lowRatio ρ p x⁻¹) (slowFactor l ρ B x) (correction p) p = 0) :
    sparseDet l 1 (δ*B) (gain l B x p) 0 (low ρ p x) = 0 := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have hh := true_low _ _ _ _ _ h
  rw [lowEq,pow_add] at hh
  have hp := polyDiff_step l (lowRatio ρ p x⁻¹) ρ
  rw [hρ] at hp
  conv_lhs at hp => arg 1; rw [lowRatio,add_sub_cancel_left,Complex.ofReal_inv]
  rw [scalar_eq hx hx hB,div_self hn,one_pow,mul_one,part_low hx,low_eq hx,q,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv]
  linear_combination (x:ℂ)⁻¹ * hh + hp

theorem unpack (hx : 0 < x) (hy : 0 < y) (he : roll y = -1)
    (hB : 0 < B) (hρ : ρ^l = -(δ:ℂ)) (p : PairVars)
    (h : system l δ ρ (p,params l ρ B x y) = 0) :
    sparseDet l 1 (δ*B) (gain l B x p) 0 (low ρ p x) = 0 ∧
    sparseDet l 1 (δ*B) (gain l B x p) 0 (high ρ p x y) = 0 := by
  simp only [system,params,Prod.mk_eq_zero] at h
  refine ⟨low_zero hx hB hρ p h.2,?_⟩
  rw [scalar_eq hx hy hB,part_high hx hy he,high_eq hx hy,q,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_one,← Complex.ofReal_div]
  exact h.1

theorem solve (hl : 0 < l) (hρ : ρ.re < 0) (hB : 0 < B)
    (hy : Tendsto Y along atTop) (δ : ℝ) :
    ∃ f : ℕ → PairVars, Tendsto f along (𝓝 0) ∧ ∀ᶠ n in along,
      system l δ ρ (f n,params l ρ B (slow l ρ B (Y n)) (Y n)) = 0 := by
  have hx := slow_large hρ hy l B
  exact (regular hl hρ δ).continue
    (by simp [PairVars,Module.finrank_prod,Complex.finrank_real_complex])
    (smooth _ _ _).contDiffAt (at_zero hl _ _)
    ((inv_scale hx).prodMk_nhds ((slow_small hρ hy l B).prodMk_nhds
      ((fastFactor_lim hρ hy l hB).prodMk_nhds (slowFactor_lim hρ hx l B))))

end Pole
end Auto

end CyclicDelay
