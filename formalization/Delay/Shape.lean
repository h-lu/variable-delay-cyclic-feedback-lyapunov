module

public import Delay.ConstantDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet
open Auto Sp Module End
open scoped ComplexConjugate
variable {f : Floquet c} {s t r : ℝ} {x y : ComplexHistory c} {z w : ℂ}

def Shape (f : Floquet c) (z : ℂ) (x y : ComplexHistory c) :=
  ∀ t : ℝ, 0 ≤ t → f.shiftC t x = Complex.exp (z*t) • (x + (t:ℂ) • y)

theorem trace_shift (f : Floquet c) (θ : Window c) (x : ComplexHistory c) :
    f.shiftC (-θ.val) x θ = x (origin c) := by
  have he (φ : History c) : f.evalTime (-θ.val) φ θ = φ (origin c) := by
    obtain ⟨a,ha,_,hg⟩ := f.rep.trajectory 0 φ
    rw [evalTime,hg _ (neg_nonneg.mpr θ.property.2),← ha,segment_at]
    change a (-θ.val + θ.val) = _
    rw [neg_add_cancel]
  change assemble _ _ _ = _
  simp only [assemble,ContinuousMap.coe_mk,he]
  exact congrArg (fun X : ComplexHistory c => X (origin c)) (assemble_parts x)

namespace Shape

theorem unshift (hx : Shape f z x y) (θ : Window c) :
    x θ + (θ.val:ℂ) • (-y θ) = wave z (x (origin c)) θ.val := by
  have he := f.trace_shift θ x
  rw [hx _ (neg_nonneg.mpr θ.property.2),ContinuousMap.smul_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,Complex.ofReal_neg,neg_smul] at he
  rw [smul_neg,← he]
  rw [mul_neg,← neg_mul]
  exact (Flow.unweight z θ.val (x θ + -((θ.val:ℂ) • y θ))).symm

theorem profile_eq (hx : Shape f z x 0) : x = profile z (x (origin c)) := by
  apply ContinuousMap.ext
  intro θ
  change x θ = wave z (x (origin c)) θ.val
  simpa only [ContinuousMap.zero_apply,neg_zero,smul_zero,add_zero] using hx.unshift θ

theorem value (hx : Shape f z x y) (hy : Shape f z y 0) (θ : Window c) (i : Row c) :
    x θ i = Complex.exp (z*θ.val) * (x (origin c) i + θ.val * y (origin c) i) := by
  have he := congrFun (hx.unshift θ) i
  have he' := congrFun (hy.unshift θ) i
  simp only [wave,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,ContinuousMap.zero_apply,
    Pi.zero_apply,neg_zero,mul_zero,add_zero] at he he'
  rw [he'] at he
  linear_combination he

theorem row (hx : Shape f z x y) (h : f.Stationary) (i : Row c) :
    z * x (origin c) i + y (origin c) i =
      (f.q.a i 0:ℂ) * x (origin c) i + (reverse f.q i:ℂ) * x (origin c) (previous i) +
        (forward f.q i:ℂ) * x (lagPoint f.η (sender i)) (sender i) := by
  have hs := (complex_origin h.coeff h.delays f.rep x i)
  have he := ((((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul z).cexp).mul
    (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (y (origin c) i)).const_add
      (x (origin c) i)))
  have hg : HasDerivWithinAt (fun t => f.shiftC t x (origin c) i)
      (z*x (origin c) i + y (origin c) i) (Ici 0) 0 := by
    have ha (t : ℝ) (ht : 0 ≤ t) : f.shiftC t x (origin c) i =
        Complex.exp (z*t)*(x (origin c) i + t*y (origin c) i) := by rw [hx _ ht];rfl
    have hh := he.hasDerivWithinAt (s := Ici (0:ℝ))
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,zero_mul,add_zero,
      Complex.ofReal_one,mul_one,one_mul] at hh
    exact hh.congr ha (ha _ le_rfl)
  exact (hg.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hs.derivWithin (uniqueDiffWithinAt_Ici _))

end Shape
end Floquet

end CyclicDelay
