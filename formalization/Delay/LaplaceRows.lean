module

public import Delay.EntireLaplace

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

theorem weight_rate (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hx : Forward (Solves (rhs q η)) x 0) (i : Row c) (z : ℂ) (ht : 0 < t) :
    HasDerivAt (weight x i z)
      (((q.a i 0:ℂ)-z)*weight x i z t + (reverse q i:ℂ)*weight x (previous i) z t +
      ((forward q i:ℂ)*Complex.exp (-z*delay η (sender i))) *
        weight x (sender i) z (t-delay η (sender i))) t := by
  have h := (forward_rate hq hd hx ht.le i).hasDerivAt (Ici_mem_nhds ht)
  have he := ((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp.mul h.ofReal_comp
  apply he.congr_deriv
  have hg (d : ℝ) : Complex.exp (-z*d) * Complex.exp (-z*(↑(t-d):ℂ)) = Complex.exp (-z*t) := by
    rw [← Complex.exp_add,← mul_add,← Complex.ofReal_add,add_sub_cancel]
  simp only [weight,force,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,mul_one]
  linear_combination -(forward q i:ℂ) * (x (t-delay η (sender i)) (sender i):ℂ) *
    hg (delay η (sender i))

def shortLap (x : Curve c) (i : Row c) (z : ℂ) (t : ℝ) := ∫ u in (0:ℝ)..t, weight x i z u

theorem weight_identity (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hx : Forward (Solves (rhs q η)) x 0) (i : Row c) (z : ℂ) (ht : 0 ≤ t) :
    ((q.a i 0:ℂ)-z)*shortLap x i z t + (reverse q i:ℂ)*shortLap x (previous i) z t +
      ((forward q i:ℂ)*Complex.exp (-z*delay η (sender i))) *
        (past x (sender i) (delay η (sender i)) z + shortLap x (sender i) z (t-delay η (sender i))) =
      weight x i z t - weight x i z 0 := by
  have h₁ := ((weight_cont x i z).intervalIntegrable (μ := volume) 0 t).const_mul ((q.a i 0:ℂ)-z)
  have h₂ := ((weight_cont x (previous i) z).intervalIntegrable (μ := volume) 0 t).const_mul
    (reverse q i:ℂ)
  let j := sender i
  let d := delay η j
  have h₃ := (((weight_cont x j z).comp (continuous_id.sub (continuous_const (y := d)))).intervalIntegrable (μ := volume) 0 t).const_mul ((forward q i:ℂ)*Complex.exp (-z*d))
  simp only [Function.comp_def,Pi.sub_apply,id,d,j] at h₃
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (weight_cont x i z).continuousOn (fun u hu => weight_rate hq hd hx i z hu.1)
    ((h₁.add h₂).add h₃)
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right
      (weight x (sender i) z),zero_sub] at he
  unfold past shortLap
  rw [intervalIntegral.integral_add_adjacent_intervals ((weight_cont _ _ _).intervalIntegrable _ _)
    ((weight_cont _ _ _).intervalIntegrable _ _)]
  exact he

theorem Rapid.lap_row (h : Rapid x) (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hx : Forward (Solves (rhs q η)) x 0) (i : Row c) (z : ℂ) :
    ((q.a i 0:ℂ)-z)*lap x i z + (reverse q i:ℂ)*lap x (previous i) z +
      ((forward q i:ℂ)*Complex.exp (-z*delay η (sender i))) *
        (past x (sender i) (delay η (sender i)) z + lap x (sender i) z) = -(x 0 i:ℂ) := by
  have hu (i : Row c) : Tendsto (shortLap x i z) atTop (𝓝 (lap x i z)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (h.integrable i z) tendsto_id
  have hd' : Tendsto (fun t : ℝ => t-delay η (sender i)) atTop atTop :=
    tendsto_atTop.mpr fun a => (eventually_ge_atTop (a+delay η (sender i))).mono
      fun _ h => le_sub_iff_add_le.mpr h
  have hv : Tendsto (fun t => weight x i z t - weight x i z 0) atTop (𝓝 (-(x 0 i:ℂ))) := by
    simpa [weight] using (h.vanish i z).sub_const (weight x i z 0)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((((hu i).const_mul _).add ((hu (previous i)).const_mul _)).add
      ((((hu (sender i)).comp hd').const_add _).const_mul _)) hv
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using weight_identity hq hd hx i z ht

end Auto

end CyclicDelay
