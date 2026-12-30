module

public import Delay.SeparateTwist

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

def harmonic (n : ℕ) := (n:ℝ)*(2*π)

theorem harmonic_large : Tendsto harmonic along atTop :=
  (tendsto_natCast_atTop_atTop.mono_left along_le).atTop_mul_const Real.two_pi_pos

theorem harmonic_one (n : ℕ) : roll (harmonic n) = 1 := by
  rw [harmonic,roll_nat,roll_two,one_pow]

theorem odd_large : Tendsto (fun n => harmonic n+π) along atTop :=
  harmonic_large.atTop_add tendsto_const_nhds

theorem odd_neg (n : ℕ) : roll (harmonic n+π) = -1 := by
  rw [roll_add,harmonic_one,one_mul,roll_pi]

namespace Separated

theorem affine_lim (hy : Tendsto Y along atTop) (t g : ℝ) :
    Tendsto (fun n => (t*Y n+g)/Y n) along (𝓝 t) := by
  simpa only [add_div,mul_div_assoc,mul_one,add_zero] using
    ((unit_ratio hy).const_mul t).add (hy.const_div_atTop g)

theorem log_exp_neg {x : ℝ} (hx : 0 < x) :
    Complex.exp (-(Real.log x:ℂ)) = (x:ℂ)⁻¹ := by
  rw [Complex.exp_neg,← Complex.ofReal_exp,Real.exp_log hx]

theorem four_first :
    Balance 2 1 (17/20) 1 (Real.log (3/20)) 1 1 (-17/3) := by
  refine ⟨one_pos,?_,?_,by norm_num [slope]⟩
  · rw [Complex.ofReal_one,mul_one,mul_one,log_exp_neg (by norm_num)]
    norm_num [Complex.I_sq]
  rw [log_exp_neg (by norm_num)]
  norm_num [Complex.I_pow_four]

theorem four_second :
    Balance 2 1 (17/20) 2 (Real.log (3/20)) (-1) (-1) (17/12) := by
  refine ⟨by norm_num,?_,?_,by norm_num [slope]⟩
  · rw [Complex.ofReal_one,mul_one,log_exp_neg (by norm_num),mul_pow,Complex.I_sq]
    norm_num
  rw [log_exp_neg (by norm_num),mul_pow,Complex.I_pow_four]
  norm_num

theorem four_full (hB : 0 < B) : Abundant 2 1 (1*B) := by
  let T := fun n => 2*harmonic n+π
  have hp (n) : roll (T n) = -1 := by
    rw [show T n = 2*harmonic n+π from rfl,two_mul,roll_add,roll_add,harmonic_one,
      one_mul,one_mul,roll_pi]
  exact abundant (by decide) (by norm_num) hB (by norm_num) (by norm_num)
    four_first four_second (by norm_num [velocity,slope]) (by norm_num [velocity,slope])
    harmonic_large (affine_lim harmonic_large 2 π)
    (fun n => by simp [harmonic_one]) (fun n => by simp [harmonic_one])
    (fun n => by simp only [Complex.ofReal_one,one_mul];exact hp n)
    (fun n => by rw [one_mul];exact hp n)

end Separated
end Auto

end CyclicDelay
