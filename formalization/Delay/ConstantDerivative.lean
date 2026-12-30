module

public import Delay.ShiftGroup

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


def lagPoint (η : Arguments c) (i : Row c) : Window c :=
  ⟨-delay η i,neg_le_neg (lag_range η i 0).2,neg_nonpos.mpr (lag_range η i 0).1⟩

def force (q : Coeff c) (η : Arguments c) (x : Curve c) (t : ℝ) (i : Row c) :=
  q.a i 0 * x t i + reverse q i * x t (previous i) +
    forward q i * x (t - delay η (sender i)) (sender i)

theorem static_rhs (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (x : Curve c) (t : ℝ) (i : Row c) : rhs q η t (segment x t) i = force q η x t i := by
  rw [rhs_segment,drive,lag_static_read hd,reverse_at hq,(hq.1 i).1 t 0,(hq.1 i).2 t 0]
  unfold force forward delay
  ring

theorem continuous_force (q : Coeff c) (η : Arguments c) (x : Curve c) (i : Row c) :
    Continuous (fun t => force q η x t i) := by
  have hc (i : Row c) := (continuous_apply i).comp x.continuous
  exact ((continuous_const.mul (hc i)).add (continuous_const.mul (hc _))).add
    (continuous_const.mul ((hc _).comp (continuous_id.sub continuous_const)))

variable {x : Curve c}

theorem forward_rate (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hx : Forward (Solves (rhs q η)) x s) (ht : s ≤ t) (i : Row c) :
    HasDerivWithinAt (fun u => x u i) (force q η x t i) (Ici s) t := by
  have hc := continuous_force q η x i
  have hf := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he (u : ℝ) (hu : s ≤ u) : x u i = x s i + ∫ v in s..u, force q η x v i := by
    simpa only [static_rhs hq hd] using (hx u hu).integral_at (u := u) ⟨hu,le_rfl⟩ i
  exact (hf.const_add _).hasDerivWithinAt.congr he (he _ ht)

theorem eval_origin (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hu : Represents (Solves (rhs q η)) U) (φ : History c) (i : Row c) :
    HasDerivWithinAt (fun t => U t 0 φ (origin c) i)
      (q.a i 0 * φ (origin c) i + reverse q i * φ (origin c) (previous i) +
        forward q i * φ (lagPoint η (sender i)) (sender i)) (Ici 0) 0 := by
  obtain ⟨x,hx,hf,he⟩ := hu.trajectory 0 φ
  have hz (t : ℝ) (ht : 0 ≤ t) : U t 0 φ (origin c) i = x t i := by
    rw [he _ ht,segment_at]
  refine HasDerivWithinAt.congr (f := fun t => x t i) ?_ hz (hz _ le_rfl)
  rw [← hx,segment_at]
  simpa only [force,lagPoint,segment,ContinuousMap.coe_mk,sub_eq_add_neg] using
    forward_rate hq hd hf le_rfl i

theorem complex_origin (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hu : Represents (Solves (rhs q η)) U) (X : ComplexHistory c) (i : Row c) :
    HasDerivWithinAt (fun t => complexExtension (U t 0) X (origin c) i)
      ((q.a i 0:ℂ) * X (origin c) i + (reverse q i:ℂ) * X (origin c) (previous i) +
        (forward q i:ℂ) * X (lagPoint η (sender i)) (sender i)) (Ici 0) 0 := by
  have he := (eval_origin hq hd hu (realPart X) i).ofReal_comp.add
    ((eval_origin hq hd hu (imagPart X) i).ofReal_comp.mul_const Complex.I)
  apply he.congr_deriv
  apply Complex.ext <;> simp [realPart,imagPart]

end Auto

end CyclicDelay
