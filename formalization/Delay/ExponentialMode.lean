module

public import Delay.CharRows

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


def wave (z : ℂ) (u : Row c → ℂ) (t : ℝ) (i : Row c) :=
  Complex.exp (z*t)*u i

theorem analytic_wave (z : ℂ) (u : Row c → ℂ) (i : Row c) (t : ℝ) :
    AnalyticAt ℝ (fun v => wave z u v i) t := by
  have h : AnalyticAt ℂ (fun v => Complex.exp (z*v)*u i) t :=
    (analyticAt_const.mul analyticAt_id).cexp'.mul analyticAt_const
  exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)

def profile (z : ℂ) (u : Row c → ℂ) : ComplexHistory c :=
  ⟨fun θ => wave z u θ.val,continuous_pi fun i =>
    (continuous_iff_continuousAt.mpr fun t => (analytic_wave z u i t).continuousAt).comp
      continuous_subtype_val⟩

def mode (z : ℂ) (u : Row c → ℂ) : Curve c :=
  ⟨fun t i => (wave z u t i).re,continuous_pi fun i =>
    Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun t =>
      (analytic_wave z u i t).continuousAt)⟩

theorem analytic_coord (z : ℂ) (u : Row c → ℂ) (i : Row c) :
    AnalyticOnNhd ℝ (fun t => mode z u t i) univ :=
  fun t _ => (Complex.reCLM.analyticAt _).comp (analytic_wave z u i t)

theorem analytic_mode (z : ℂ) (u : Row c → ℂ) :
    AnalyticOnNhd ℝ (fun t => mode z u t) univ := by
  intro t ht
  exact (analyticAt_pi_iff (f := fun i t => mode z u t i)).mpr
    fun i => analytic_coord z u i t ht

theorem profile_origin (z : ℂ) (u : Row c → ℂ) : profile z u (origin c) = u := by
  funext i
  change wave z u 0 i = _
  simp [wave]

theorem profile_ne (z : ℂ) (hu : u ≠ 0) : profile z u ≠ 0 :=
  fun he => hu ((profile_origin z u).symm.trans (congrArg (fun v => v (origin c)) he))

theorem wave_add (z : ℂ) (u : Row c → ℂ) (t s : ℝ) (i : Row c) :
    wave z u (t+s) i = Complex.exp (z*t)*wave z u s i := by
  simp only [wave,Complex.ofReal_add,mul_add,Complex.exp_add,mul_assoc]

theorem mode_seg (z : ℂ) (u : Row c → ℂ) (t : ℝ) :
    segment (mode z u) t = realPart (Complex.exp (z*t) • profile z u) := by
  ext θ i
  exact congrArg Complex.re (wave_add z u t θ.val i)

theorem mode_imag (z : ℂ) (u : Row c → ℂ) (t : ℝ) :
    segment (mode z ((-Complex.I) • u)) t = imagPart (Complex.exp (z*t) • profile z u) := by
  ext θ i
  change (wave z _ (t+θ.val) i).re = (Complex.exp (z*t) * wave z u θ.val i).im
  rw [wave_add]
  simp only [wave,Pi.smul_apply,smul_eq_mul]
  rw [show ∀ a b c : ℂ, a*(b*(-Complex.I*c)) = -Complex.I*(a*(b*c)) by intros;ring]
  simp

theorem wave_deriv (z : ℂ) (u : Row c → ℂ) (i : Row c) (t : ℝ) :
    HasDerivAt (fun t => mode z u t i) (z*wave z u t i).re t := by
  have h : HasDerivAt (fun t : ℂ => Complex.exp (z*t)*u i) (z*wave z u t i) (t:ℂ) := by
    convert (((hasDerivAt_id' (t:ℂ)).const_mul z).cexp.mul_const (u i)) using 1
    unfold wave
    ring
  exact h.real_of_complex

theorem mode_bound (z : ℂ) (u : Row c → ℂ) (t : ℝ) :
    ‖mode z u t‖ ≤ ‖u‖*Real.exp (z.re*t) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (Complex.abs_re_le_norm (wave z u t i)).trans ?_
  rw [wave,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    mul_zero,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (Real.exp_pos _).le

end Auto

end CyclicDelay
