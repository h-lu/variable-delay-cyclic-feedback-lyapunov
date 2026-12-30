module

public import Delay.DistinctExponents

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


def Commensurate (z w : ℂ) := ∃ r : ℚ, z.im / w.im = (r:ℝ)

structure Resonance (q : Coeff c) (η : Arguments c) (z w : ℂ) : Prop where
  negative : z.re < 0
  equal : z.re = w.re
  lower : 0 ≤ z.im
  higher : z.im < w.im
  strict : 0 < delay η (first c) → 0 < z.im
  periods : Commensurate z w
  left : Characteristic q η z
  right : Characteristic q η w

theorem Resonance.cluster (h : Resonance q η z w) : RootCluster q η z.re :=
  ⟨z,w,rfl,h.equal.symm,h.lower,h.higher,h.strict,h.left,reflect_root h.left,h.right,
    reflect_root h.right⟩

theorem whole_rotation {n : ℤ} (h : z.im * t = (n:ℝ)*(2*Real.pi)) :
    Complex.exp (z*t) = (Real.exp (z.re*t):ℂ) := by
  rw [Complex.ofReal_exp,Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n,?_⟩
  apply Complex.ext <;> simp [h]

theorem Commensurate.repeats (hh : Commensurate z w) (hw : 0 < w.im) :
    ∃ h : ℝ, 0 < h ∧ ∀ n : ℤ,
      Complex.exp (z*((n:ℝ)*h:ℝ)) = (Real.exp (z.re*((n:ℝ)*h)):ℂ) ∧
      Complex.exp (w*((n:ℝ)*h:ℝ)) = (Real.exp (w.re*((n:ℝ)*h)):ℂ) := by
  obtain ⟨r,hr⟩ := hh
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def,div_eq_div_iff hw.ne' hp.ne'] at hr
  let h := (r.den:ℝ)*(2*Real.pi)/w.im
  have hz : z.im * h = r.num*(2*Real.pi) := by
    unfold h
    field_simp
    linear_combination hr
  have hw' : w.im * h = r.den*(2*Real.pi) := mul_div_cancel₀ _ hw.ne'
  refine ⟨h,by unfold h; positivity,fun n => ⟨?_,?_⟩⟩
  · apply whole_rotation (n := n*r.num)
    rw [mul_left_comm,hz,Int.cast_mul,mul_assoc]
  apply whole_rotation (n := n*(r.den:ℤ))
  rw [mul_left_comm,hw',Int.cast_mul,Int.cast_natCast,mul_assoc]

theorem wave_first (hu : u (first c) = 1) (z : ℂ) (t : ℝ) :
    mode z u t (first c) = Real.exp (z.re*t)*Real.cos (z.im*t) := by
  change (Complex.exp (z*t)*_).re = _
  simp [hu,Complex.exp_re]

theorem wave_not_same (hu : u (first c) = 1) (hv : v (first c) = 1)
    (he : z.re = w.re) (hl : 0 ≤ z.im) (hh : z.im < w.im) :
    ∃ t, mode z u t ≠ mode w v t := by
  have hw := hl.trans_lt hh
  let t := Real.pi/w.im
  have ht : 0 < t := div_pos Real.pi_pos hw
  have hw' : w.im*t = Real.pi := mul_div_cancel₀ _ hw.ne'
  have hz := mul_lt_mul_of_pos_right hh ht
  have hc := Real.strictAntiOn_cos
    (show z.im*t ∈ Icc (0:ℝ) Real.pi from ⟨mul_nonneg hl ht.le,hz.le.trans_eq hw'⟩)
    (show w.im*t ∈ Icc (0:ℝ) Real.pi from ⟨(mul_pos hw ht).le,hw'.le⟩) hz
  refine ⟨t,fun h => ?_⟩
  have h' := congrFun h (first c)
  rw [wave_first hu,wave_first hv,he] at h'
  exact hc.ne' (mul_left_cancel₀ (Real.exp_pos _).ne' h')

theorem analytic_history_ne {x : Curve c} (hx : AnalyticOnNhd ℝ (fun u => x u) univ)
    (hn : ∃ t, x t ≠ 0) (s : ℝ) : segment x s ≠ 0 := by
  intro he
  have he' : (fun u => x u) =ᶠ[𝓝 (s-c.r/2)] (fun _ => 0) := by
    filter_upwards [Icc_mem_nhds (by linarith [c.hr] : s-c.r < s-c.r/2)
      (by linarith [c.hr] : s-c.r/2 < s)] with u hu
    let θ : Window c := ⟨u-s,by constructor <;> linarith [hu.1,hu.2]⟩
    have ht : segment x s θ = x u := by change x (s+(u-s)) = _; rw [add_sub_cancel]
    exact ht.symm.trans (congrArg (fun φ => φ θ) he)
  obtain ⟨t,ht⟩ := hn
  exact ht (congrFun (hx.eq_of_eventuallyEq analyticOnNhd_const he') t)

end Auto

end CyclicDelay
