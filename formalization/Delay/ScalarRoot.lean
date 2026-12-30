module

public import Delay.CharScalar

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


def amp (q : Coeff c) (η : Arguments c) (z : ℂ) :=
  conti (liftedA q η z) (liftedB q η z)

def advance (q : Coeff c) (η : Arguments c) (z : ℂ) :=
  stepC (liftedA q η z) (liftedB q η z)

theorem advance_val (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :
    advance q η z i = liftRow q η z i *
      ((z-q.a i 0)*amp q η z i - (reverse q i:ℂ)*amp q η z (previous i)) := by
  unfold advance stepC amp liftedA liftedB
  ring

theorem advance_next (hi : i ≠ lastRow c) : amp q η z (sender i) = advance q η z i :=
  conti_next _ _ hi

theorem amp_first (q : Coeff c) (η : Arguments c) (z : ℂ) :
    amp q η z (first c) = 1 := conti_first _ _

theorem Kernel.next (h : Kernel q η z u) (hq : ConstantCase b J q) (i : Row c) :
    u (sender i) = liftRow q η z i * ((z-q.a i 0)*u i - (reverse q i:ℂ)*u (previous i)) := by
  rw [h i,add_sub_cancel_left,← mul_assoc,lift_cancel hq,one_mul]

theorem Kernel.canonical (h : Kernel q η z u) (hq : ConstantCase b J q) (i : Row c) :
    amp q η z i * u (first c) = u i := by
  induction i using rows with
  | h₀ => rw [amp_first,one_mul]
  | h i hi hh hp =>
    rw [advance_next hi,advance_val,h.next hq]
    linear_combination liftRow q η z i * (z-(q.a i 0:ℂ)) * hh -
      liftRow q η z i * (reverse q i:ℂ) * hp

theorem Kernel.close (h : Kernel q η z u) (hq : ConstantCase b J q) (i : Row c) :
    advance q η z i * u (first c) = u (sender i) := by
  rw [advance_val,h.next hq]
  linear_combination liftRow q η z i * (z-(q.a i 0:ℂ)) * h.canonical hq i -
    liftRow q η z i * (reverse q i:ℂ) * h.canonical hq (previous i)

theorem closed_amp (hq : ConstantCase b J q) (hz : closureEq q η z = 0) :
    Kernel q η z (amp q η z) := by
  intro i
  have he : amp q η z (sender i) = advance q η z i := by
    by_cases hi : i = lastRow c
    · rw [hi,(successor_last c).1,amp_first]
      exact (sub_eq_zero.mp hz).symm
    exact advance_next hi
  rw [he,advance_val,← mul_assoc _ (liftRow _ _ _ _),mul_comm _ (liftRow _ _ _ _),
    lift_cancel hq,one_mul,add_sub_cancel]

theorem scalar_root (hq : ConstantCase b J q) : Characteristic q η z ↔ chi q η z = 0 := by
  rw [chi_eq hq,mul_eq_zero,or_iff_right (closing_ne hq η z)]
  constructor
  · intro hh
    obtain ⟨u,hu,h⟩ := normalized hq hh
    have he := h.close hq (lastRow c)
    rw [(successor_last c).1,hu,mul_one] at he
    exact sub_eq_zero.mpr he
  intro hz
  refine characteristic.mpr ⟨_,fun he => (one_ne_zero (α := ℂ)) ?_,closed_amp hq hz⟩
  exact (amp_first q η z).symm.trans (congrFun he _)

end Auto

end CyclicDelay
