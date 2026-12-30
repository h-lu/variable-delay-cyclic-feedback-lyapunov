module

public import Delay.MeanSufficient
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral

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

def weight (x : Curve c) (i : Row c) (z : ℂ) (t : ℝ) := Complex.exp (-z*t) * x t i

def lap (x : Curve c) (i : Row c) (z : ℂ) := ∫ t : ℝ in Ioi 0, weight x i z t

def past (x : Curve c) (i : Row c) (d : ℝ) (z : ℂ) := ∫ t : ℝ in -d..0, weight x i z t

theorem weight_cont (x : Curve c) (i : Row c) (z : ℂ) : Continuous (weight x i z) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    (Complex.continuous_ofReal.comp (continuous_coord _ _))

theorem weight_norm (x : Curve c) (i : Row c) (z : ℂ) (t : ℝ) :
    ‖weight x i z t‖ = Real.exp (-z.re*t)*‖x t i‖ := by
  rw [weight,norm_mul,exp_norm,Complex.neg_re,Complex.norm_real]

theorem Rapid.major (h : Rapid x) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -a ≤ z.re → ∀ t : ℝ, 0 ≤ t → ∀ i,
      ‖weight x i z t‖ ≤ C*Real.exp (-2*t) := by
  obtain ⟨C,hc,he⟩ := h (|a|+2) (by positivity)
  refine ⟨C,hc,fun z hz t ht i => ?_⟩
  rw [weight_norm]
  refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (x t) i).trans (he t ht))
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  gcongr
  nlinarith [le_abs_self a]

theorem Rapid.major' (h : Rapid x) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -a ≤ z.re → ∀ t : ℝ, 0 ≤ t → ∀ i,
      ‖weight x i z t‖ ≤ C*Real.exp (-t) ∧ ‖weight x i z t * (-t:ℝ)‖ ≤ C*Real.exp (-t) := by
  obtain ⟨C,hc,he⟩ := h.major a
  refine ⟨C,hc,fun z hz t ht i => ⟨(he z hz t ht i).trans ?_,?_⟩⟩
  · gcongr;linarith
  rw [norm_mul,Complex.norm_real,norm_neg,Real.norm_of_nonneg ht]
  refine (mul_le_mul (he z hz t ht i) (show t ≤ Real.exp t by linarith [Real.add_one_le_exp t])
    ht (by positivity)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show -2*t+t = -t by ring]

theorem Rapid.integrable (h : Rapid x) (i : Row c) (z : ℂ) :
    IntegrableOn (weight x i z) (Ioi 0) := by
  obtain ⟨C,_,he⟩ := h.major' (-z.re)
  refine ((integrableOn_exp_neg_Ioi 0).integrable.const_mul C).mono'
    (weight_cont _ _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (he z (neg_neg _).le _ (le_of_lt ht) i).1

theorem Rapid.vanish (h : Rapid x) (i : Row c) (z : ℂ) :
    Tendsto (weight x i z) atTop (𝓝 0) := by
  obtain ⟨C,_,he⟩ := h.major' (-z.re)
  have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))).const_mul C
  rw [mul_zero] at hh
  exact squeeze_zero_norm' ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    (he z (neg_neg _).le t ht i).1) hh

end Auto

end CyclicDelay
