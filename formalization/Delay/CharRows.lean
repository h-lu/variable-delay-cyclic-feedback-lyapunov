module

public import Delay.UniformCutoff
public import Mathlib.Analysis.Complex.RealDeriv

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


def delay (η : Arguments c) (i : Row c) := lag η i 0
def forward (q : Coeff c) (i : Row c) := rowSign i * q.b i 0
def reverse (q : Coeff c) (i : Row c) := backCoeff q i 0

def Kernel (q : Coeff c) (η : Arguments c) (z : ℂ) (u : Row c → ℂ) :=
  ∀ i, (z-q.a i 0) * u i = (reverse q i:ℂ) * u (previous i) +
    (forward q i:ℂ) * Complex.exp (-z * delay η (sender i)) * u (sender i)

theorem characteristic : Characteristic q η z ↔ ∃ u, u ≠ 0 ∧ Kernel q η z u := by
  have he (u : Row c → ℂ) (i : Row c) :
      (if h : i.val = 0 then 0 else (q.back ⟨i,h⟩ 0:ℂ)*u (previous i)) =
      (reverse q i:ℂ)*u (previous i) := by
    unfold reverse backCoeff; split <;> simp
  simp only [Characteristic,he,Kernel,forward,delay,Complex.ofReal_mul]

theorem reverse_at (hq : ConstantCoefficients q) (i : Row c) (t : ℝ) :
    backCoeff q i t = reverse q i := by
  unfold reverse backCoeff
  split
  · rfl
  exact hq.2 _ _ _

theorem zero_reverse (q : Coeff c) : reverse q (first c) = 0 := by simp [reverse,backCoeff,first]

theorem forward_ne (h : ConstantCase b J q) (i : Row c) : forward q i ≠ 0 :=
  mul_ne_zero (abs_pos.mp (by rw [rowSign_abs];exact one_pos)) (h.bpos _).ne'

theorem Kernel.smul (h : Kernel q η z u) (a : ℂ) : Kernel q η z (a • u) := by
  intro i
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination a * h i

theorem Kernel.reflect (h : Kernel q η z u) : Kernel q η (conj z) (fun i => conj (u i)) := by
  intro i
  simpa only [map_sub,map_add,map_mul,map_neg,Complex.conj_ofReal,← Complex.exp_conj] using
    congrArg (starRingEnd ℂ) (h i)

theorem reflect_root (h : Characteristic q η z) : Characteristic q η (conj z) := by
  obtain ⟨u,hu,hk⟩ := characteristic.mp h
  refine characteristic.mpr ⟨_,fun he => hu (funext fun i => ?_),hk.reflect⟩
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp (congrFun he i)

theorem Kernel.first_ne (h : Kernel q η z u) (hq : ConstantCase b J q) (hn : u ≠ 0) :
    u (first c) ≠ 0 := by
  intro he
  apply hn
  funext i
  change u i = 0
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i.val = 0
    · exact (congrArg u (show i = first c from Fin.ext hi)).trans he
    let j := previous i
    have hj : j < i := previous_lt hi
    have hs : sender j = i := by simpa [receiver,hi,j] using sender_receiver i
    have hx : reverse q j * u (previous j) = (0:ℂ) := by
      by_cases hh : j.val = 0
      · rw [show j = first c from Fin.ext hh,zero_reverse]; simp
      rw [ih _ ((previous_lt hh).trans hj),mul_zero]
    have hy := h j
    rw [ih _ hj,mul_zero,hx,zero_add,hs] at hy
    exact (mul_eq_zero.mp hy.symm).resolve_left
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (forward_ne hq _)) (Complex.exp_ne_zero _))

theorem normalized (hq : ConstantCase b J q) (hz : Characteristic q η z) :
    ∃ u, u (first c) = 1 ∧ Kernel q η z u := by
  obtain ⟨u,hn,hh⟩ := characteristic.mp hz
  exact ⟨_,inv_mul_cancel₀ (hh.first_ne hq hn),hh.smul (u (first c))⁻¹⟩

end Auto

end CyclicDelay
