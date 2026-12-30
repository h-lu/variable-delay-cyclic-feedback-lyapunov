module

public import Delay.SlowLeft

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

variable {x : Curve c} {a d : ℝ}

def liftRow (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :=
  Complex.exp (z*delay η (sender i)) * (forward q i:ℂ)⁻¹

def atZero (q : Coeff c) (η : Arguments c) (i : Row c) :=
  (if delay η (sender i) = 0 then (1:ℂ) else 0) * (forward q i:ℂ)⁻¹

def liftedA (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :=
  liftRow q η z i * (z-q.a i 0)

def liftedB (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :=
  liftRow q η z i * reverse q i

def frozenA (q : Coeff c) (η : Arguments c) (i : Row c) :=
  atZero q η i * (0-q.a i 0)

def frozenB (q : Coeff c) (η : Arguments c) (i : Row c) :=
  atZero q η i * reverse q i

def closureEq (q : Coeff c) (η : Arguments c) (z : ℂ) :=
  finish (liftedA q η z) (liftedB q η z) - 1

theorem lift_cancel (hq : ConstantCase b J q) (η : Arguments c) (z : ℂ) (i : Row c) :
    liftRow q η z i * ((forward q i:ℂ)*Complex.exp (-z * delay η (sender i))) = 1 := by
  rw [liftRow,mul_comm (forward q i:ℂ),mul_mul_mul_comm,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,
    one_mul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (forward_ne hq i))]

theorem Rapid.remainder (h : Rapid x) (hq : ConstantCase b J q) (hd : ∀ j, Static (lag η j))
    (hx : Forward (Solves (rhs q η)) x 0) (i : Row c) (z : ℂ) :
    lap x (sender i) z - (liftedA q η z i * lap x i z - liftedB q η z i * lap x (previous i) z) =
    -liftRow q η z i * x 0 i - past x (sender i) (delay η (sender i)) z := by
  have he := congrArg (liftRow q η z i * ·) (h.lap_row hq.1 hd hx i z)
  rw [mul_add,← mul_assoc _ (_ * Complex.exp _) _,lift_cancel hq,one_mul] at he
  unfold liftedA liftedB
  linear_combination he

theorem lift_slow (q : Coeff c) (η : Arguments c) (i : Row c) :
    SlowLeft (fun z => liftRow q η z i) :=
  (SlowLeft.exp (lag_range η _ _).1).mul (SlowLeft.const _)

theorem closure_form (q : Coeff c) (η : Arguments c) :
    ExpForm (closureEq q η) (finish (frozenA q η) (frozenB q η)-1) := by
  have he (i : Row c) : ExpForm (fun z => liftRow q η z i) (atZero q η i) :=
    (ExpForm.exp (lag_range η _ _).1).mul (ExpForm.const _)
  apply ExpForm.sub _ (ExpForm.const _)
  exact form_finish (A := liftedA q η) (B := liftedB q η)
    (fun i => (he i).mul (ExpForm.variable_form.sub (ExpForm.const _)))
    (fun i => (he i).mul (ExpForm.const _))

theorem zero_from_closure (hq : ConstantCase b J q) (hd : ∀ j, Static (lag η j))
    (he : finish (frozenA q η) (frozenB q η) ≠ 1) : ZeroFrom q η := by
  intro x hx h
  obtain ⟨D,hD,hr⟩ := h.right_bound
  apply h.zero_of_lap hq.1 hd hx
  intro i
  apply (closure_form q η).quotient_zero (sub_ne_zero.mpr he) (h.entire i) hD
    (fun _ hz => hr _ hz i) _ (h.lap_zero_atTop i)
  apply slow_finish (A := liftedA q η) (B := liftedB q η) (L := fun z i => lap x i z)
  · exact fun i => (lift_slow _ _ _).mul (SlowLeft.variable_form.sub (SlowLeft.const _))
  · exact fun i => (lift_slow _ _ _).mul (SlowLeft.const _)
  intro j
  simp only [h.remainder hq hd hx]
  have hh : SlowLeft (fun z => -liftRow q η z j) := by
    simpa only [neg_one_mul] using (SlowLeft.const (-1)).mul (lift_slow q η j)
  exact (hh.mul (SlowLeft.const _)).sub (SlowLeft.bounded fun z hz =>
    past_bound _ _ (lag_range _ _ _ ) hz)

end Auto

end CyclicDelay
