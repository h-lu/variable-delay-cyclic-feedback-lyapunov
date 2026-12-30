module

public import Delay.RestoreLinks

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

def roll (x : ℝ) := Complex.exp (-(x:ℂ)*I)

theorem roll_norm (x : ℝ) : ‖roll x‖ = 1 := by
  rw [roll,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]

theorem roll_square (x : ℝ) : (roll x).re^2 + (roll x).im^2 = 1 := by
  simpa [Complex.normSq_apply,sq,roll_norm] using Complex.normSq_eq_norm_sq (roll x)

theorem roll_re (x : ℝ) : (roll x).re = Real.cos x := by simp [roll,Complex.exp_re]

theorem roll_im (x : ℝ) : (roll x).im = -Real.sin x := by simp [roll,Complex.exp_im]

theorem roll_add (x y : ℝ) : roll (x+y) = roll x*roll y := by
  simp only [roll,Complex.ofReal_add,neg_add,add_mul,Complex.exp_add]

theorem roll_neg (x : ℝ) : roll (-x) = conj (roll x) := by
  simp [roll,← Complex.exp_conj]

theorem roll_sub (x y : ℝ) : roll (x-y) = roll x*conj (roll y) := by
  rw [sub_eq_add_neg,roll_add,roll_neg]

theorem roll_nat (n : ℕ) (x : ℝ) : roll (n*x) = roll x^n := by
  simp only [roll,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.exp_nat_mul]
  congr 1
  ring

theorem roll_zero : roll 0 = 1 := by simp [roll]

theorem roll_pi : roll π = -1 := by rw [roll,neg_mul,Complex.exp_neg_pi_mul_I]

theorem roll_two : roll (2*π) = 1 := by rw [two_mul,roll_add,roll_pi,neg_mul_neg,one_mul]

theorem roll_surj (hz : ‖z‖ = 1) : ∃ x, roll x = z := by
  refine ⟨-z.arg,?_⟩
  simpa [roll,hz] using Complex.norm_mul_exp_arg_mul_I z

theorem roll_start (hδ : δ = 1 ∨ δ = -1) (l : ℕ) :
    ∃ x, (δ:ℂ)*roll x = -I^l := by
  obtain ⟨x,hx⟩ := roll_surj (z := -(δ:ℂ)*I^l) (by
    rcases hδ with h|h <;> simp [h,norm_pow])
  refine ⟨x,?_⟩
  rw [hx]
  rcases hδ with h|h <;> simp [h]

theorem roll_returns (d : ℝ) :
    ∃ t : ℕ → ℝ, Tendsto t along atTop ∧ (∀ n, roll (t n) = 1) ∧
      Tendsto (fun n => roll (d*t n)) along (𝓝 1) := by
  obtain ⟨N,hN,hn⟩ := Sp.simultaneous (z := fun _ : Unit => roll (d*(2*π)))
    (fun _ => roll_norm _)
  exact ⟨fun n => (N n:ℝ)*(2*π),
    (tendsto_natCast_atTop_atTop.comp hN).atTop_mul_const Real.two_pi_pos,
    fun n => by rw [roll_nat,roll_two,one_pow], (hn ()).congr' <|
      Eventually.of_forall fun n => by dsimp;rw [mul_left_comm d (N n:ℝ),roll_nat]⟩

theorem roll_shift (d x : ℝ) :
    ∃ t : ℕ → ℝ, Tendsto t along atTop ∧ (∀ n, roll (t n) = roll x) ∧
      Tendsto (fun n => roll (d*t n)) along (𝓝 (roll (d*x))) := by
  obtain ⟨u,hu,hh,he⟩ := roll_returns d
  refine ⟨fun n => x+u n,?_,fun n => by rw [roll_add,hh,mul_one],?_⟩
  · exact tendsto_atTop.mpr fun B => (hu.eventually (eventually_ge_atTop (B-x))).mono
      fun n hn => by linarith
  simpa only [mul_add,roll_add,mul_one] using he.const_mul (roll (d*x))

def angled (d : ℝ) (z : ℂ) :=
  z.re^2 ≠ (1-d)*(z.re^2+z.im^2)

def Rotating (l : ℕ) (d δ : ℝ) :=
  ∃ x y : ℝ, x < y ∧ (δ:ℂ)*roll x = -I^l ∧ roll y = roll x ∧
    0 < (roll (d*x)-roll (d*y)).re ∧
    (l = 0 → angled d (roll (d*x)-roll (d*y)))

end Auto

end CyclicDelay
