module

public import Delay.ExponentialMode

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


theorem Kernel.rates (h : Kernel q η z u) (hq : ConstantCoefficients q)
    (hd : ∀ j, Static (lag η j)) (i : Row c) (t : ℝ) :
    z * wave z u t i = (q.a i t:ℂ) * wave z u t i +
      (backCoeff q i t:ℂ) * wave z u t (previous i) +
      (q.b i t:ℂ) * ((rowSign i:ℂ) * wave z u (η.read (sender i) t) (sender i)) := by
  rw [lag_static_read hd,sub_eq_add_neg,wave_add,(hq.1 i).1 t 0,(hq.1 i).2 t 0,reverse_at hq]
  simp only [wave,Complex.ofReal_neg,mul_neg,← neg_mul]
  have he := h i
  rw [forward,Complex.ofReal_mul,delay] at he
  linear_combination Complex.exp (z*t) * he

theorem Kernel.flow (h : Kernel q η z u) (hq : ConstantCoefficients q)
    (hd : ∀ j, Static (lag η j)) : Entire (Solves (rhs q η)) (mode z u) := by
  refine fun s t hst => ⟨hst,fun i =>
    ⟨(analytic_coord z u i).contDiff.contDiffOn.absolutelyContinuousOnInterval,
    ae_of_all _ fun t => ?_⟩⟩
  have he := wave_deriv z u i t
  rw [h.rates hq hd] at he
  rw [rhs_segment,drive]
  simpa only [Complex.add_re,Complex.re_ofReal_mul,mode,ContinuousMap.coe_mk] using he

theorem Kernel.evolve (h : Kernel q η z u) (hq : ConstantCoefficients q)
    (hd : ∀ j, Static (lag η j)) (hu : Represents (Solves (rhs q η)) U)
    (ht : 0 ≤ t) :
    complexExtension (U t 0) (profile z u) = Complex.exp (z*t) • profile z u := by
  have he := hu.2 _ _ _ (h.flow hq hd _ _ ht)
  have hi := hu.2 _ _ _ ((h.smul (-Complex.I)).flow hq hd _ _ ht)
  rw [mode_seg,mode_seg,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul] at he
  rw [mode_imag,mode_imag,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul] at hi
  have hh := complexifies_extension (U t 0) (profile z u)
  exact complexHistory_ext (hh.1.trans he) (hh.2.trans hi)

theorem exp_norm (z : ℂ) (t : ℝ) : ‖Complex.exp (z*t)‖ = Real.exp (z.re*t) := by
  simp [Complex.norm_exp]

theorem Kernel.in_ring (h : Kernel q η z u) (hn : u ≠ 0) (hq : ConstantCoefficients q)
    (hd : ∀ j, Static (lag η j)) (hu : Represents (Solves (rhs q η)) U)
    (ht : 0 ≤ t) :
    profile z u ∈ Sp.ringSpace (complexExtension (U t 0)) (Real.exp (z.re*t)) := by
  have he := h.evolve hq hd hu ht
  have hm : Multiplier (complexExtension (U t 0)) (Complex.exp (z*t)) :=
    ⟨Complex.exp_ne_zero _,Sp.eigen he (profile_ne z hn)⟩
  apply Sp.in_part (a := fun x => Real.exp (z.re*t) = x) hm (exp_norm z t).symm
  exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr he)

end Auto

end CyclicDelay
