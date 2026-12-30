module

public import Delay.LaplaceRows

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

theorem prior_bound (x : Curve c) (i : Row c) (hd : d ≤ c.r)
    (ht : t ∈ Ioc (-d) 0) : ‖x t i‖ ≤ ‖segment x 0‖ := by
  have he := norm_coord_le (segment x 0) ⟨t,⟨(neg_le_neg hd).trans ht.1.le,ht.2⟩⟩ i
  simpa only [segment,ContinuousMap.coe_mk,zero_add] using he

theorem past_bound (x : Curve c) (i : Row c) (hd : d ∈ Icc 0 c.r) (hz : z.re ≤ 1) :
    ‖past x i d z‖ ≤ Real.exp d * ‖segment x 0‖ * |0- -d| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le (neg_nonpos.mpr hd.1)]
  intro t ht
  rw [weight_norm]
  apply mul_le_mul _ (prior_bound x i hd.2 ht) (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  nlinarith [ht.1,ht.2]

theorem weighted_past_zero (x : Curve c) (i : Row c) (hd : d ∈ Icc 0 c.r) :
    Tendsto (fun u : ℝ => Complex.exp (-(u:ℂ)*d) * past x i d u) atTop (𝓝 0) := by
  let F (u t : ℝ) := Complex.exp (-(u:ℂ)*d) * weight x i u t
  have hn (u t : ℝ) : ‖F u t‖ = Real.exp (-(u*(d+t)))*‖x t i‖ := by
    unfold F
    rw [norm_mul,exp_norm,weight_norm,← mul_assoc,← Real.exp_add]
    simp only [Complex.neg_re,Complex.ofReal_re,mul_add,neg_add,neg_mul]
  have hl : Tendsto (fun u : ℝ => ∫ t in Ioc (-d) 0, F u t) atTop
      (𝓝 (∫ _ in Ioc (-d) 0, (0:ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖segment x 0‖)
    · exact Eventually.of_forall fun _ => (continuous_const.mul (weight_cont _ _ _)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hn]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hu (by linarith [ht.1]))))).trans (prior_bound x i hd.2 ht)
    · exact integrableOn_const measure_Ioc_lt_top.ne
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [hn]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (show 0 < d+t by linarith [ht.1]))).mul_const ‖x t i‖
  simpa only [F,integral_const_mul,integral_zero,past,
    intervalIntegral.integral_of_le (neg_nonpos.mpr hd.1)] using hl

theorem Rapid.zero_of_lap (h : Rapid x) (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hx : Forward (Solves (rhs q η)) x 0) (hl : ∀ i z, lap x i z = 0) : x 0 = 0 := by
  funext i
  have hh := (weighted_past_zero x (sender i) (lag_range η (sender i) 0)).const_mul
    (forward q i:ℂ)
  rw [mul_zero] at hh
  have he : -(x 0 i:ℂ) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hh
    exact Eventually.of_forall fun u => by
      simpa only [hl,mul_zero,zero_add,add_zero,mul_assoc,delay] using
        (h.lap_row hq hd hx i (u:ℂ)).symm
  exact Complex.ofReal_eq_zero.mp (neg_eq_zero.mp he)

end Auto

end CyclicDelay
