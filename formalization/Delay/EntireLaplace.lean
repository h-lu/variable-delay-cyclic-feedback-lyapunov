module

public import Delay.LaplaceWeight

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

theorem weight_deriv (x : Curve c) (i : Row c) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w => weight x i w t) (weight x i z t * (-t:ℝ)) z := by
  apply (((hasDerivAt_id' z).neg.mul_const (t:ℂ)).cexp.mul_const (x t i:ℂ)).congr_deriv
  rw [weight,Complex.ofReal_neg,Pi.neg_apply]
  ring

theorem Rapid.entire (h : Rapid x) (i : Row c) : Differentiable ℂ (lap x i) := by
  intro z
  obtain ⟨C,_,he⟩ := h.major' (1-z.re)
  have hs : {w : ℂ | -(1-z.re) ≤ w.re} ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt.eventually (le_mem_nhds (by linarith : -(1-z.re)<z.re))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := weight x i)
    (F' := fun w t => weight x i w t * (-t:ℝ)) hs
    (Eventually.of_forall fun _ => (weight_cont _ _ _).aestronglyMeasurable)
    (h.integrable i z) ((weight_cont _ _ _).mul
      (Complex.continuous_ofReal.comp continuous_id.neg)).aestronglyMeasurable ?_
    ((integrableOn_exp_neg_Ioi 0).integrable.const_mul C)
    (ae_of_all _ fun t w _ => weight_deriv _ _ _ _)).2.differentiableAt
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
  exact (he w hw _ (le_of_lt ht) i).2

theorem Rapid.right_bound (h : Rapid x) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.re → ∀ i,
    ‖lap x i z‖ ≤ C := by
  obtain ⟨C,hc,he⟩ := h.major' 0
  refine ⟨C,hc,fun z hz i => ?_⟩
  apply (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).integrable.const_mul C)
    ?_).trans
  · rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (he z (by simpa) _ (le_of_lt ht) i).1

theorem Rapid.lap_zero_atTop (h : Rapid x) (i : Row c) :
    Tendsto (fun t : ℝ => lap x i t) atTop (𝓝 0) := by
  obtain ⟨C,hc,he⟩ := h.major' 0
  have ht : (∫ _ : ℝ in Ioi (0:ℝ), (0:ℂ)) = 0 := integral_zero _ _
  rw [← ht]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun u : ℝ => weight x i (u:ℂ)) _ (Eventually.of_forall fun _ =>
      (weight_cont _ _ _).aestronglyMeasurable) ?_
    ((integrableOn_exp_neg_Ioi 0).integrable.const_mul C) ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (he u (by simpa) t (le_of_lt ht) i).1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have he' := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_mul_const (show 0 < t from ht)))).mul_const ‖x t i‖
  rw [zero_mul] at he'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def,id,weight_norm,Complex.ofReal_re,neg_mul] using he'

end Auto

end CyclicDelay
