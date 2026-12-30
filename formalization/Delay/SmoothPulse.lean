module

public import Delay.Glue
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

/-- C¹ signals before and after interpolation with a constant. -/
structure Smooth where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  derivAt : ∀ t, HasDerivAt val (slope t) t
  cont : Continuous slope

theorem Smooth.continuous (f : Smooth) : Continuous f.val :=
  continuous_iff_continuousAt.mpr fun t => (f.derivAt t).continuousAt

def primitive (a : ℝ) (f : ℝ → ℝ) (hc : Continuous f) : Smooth where
  val t := ∫ v in a..t, f v
  slope := f
  derivAt _ := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  cont := hc

def ramp (a : ℝ) : Smooth where
  val t := t-a
  slope _ := 1
  derivAt t := (hasDerivAt_id' t).sub_const a
  cont := continuous_const

def quadratic (a b : ℝ) : Smooth where
  val t := (t-a)*(t-b)
  slope t := (t-b)+(t-a)
  derivAt t := by
    have h := ((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_id' t).sub_const b)
    rw [one_mul,mul_one] at h
    exact h
  cont := (continuous_id.sub continuous_const).add (continuous_id.sub continuous_const)

abbrev Cut := ContDiffBump (0:ℝ)

def innerCut (c : Cycle) : Cut :=
  ⟨4*c.r,5*c.r,by linarith [c.hr],by linarith [c.hr]⟩

def outerCut (c : Cycle) : Cut :=
  ⟨7*c.r,8*c.r,by linarith [c.hr],by linarith [c.hr]⟩

variable {t s a m L A R : ℝ} {χ : Cut} {f : Smooth}

theorem cut_deriv_at (χ : Cut) (s : ℝ) : HasDerivAt χ (deriv χ s) s :=
  (χ.contDiff (n := 1) |>.differentiable (by simp) s).hasDerivAt

theorem cut_deriv_cont (χ : Cut) : Continuous (deriv χ) :=
  χ.contDiff (n := 1) |>.continuous_deriv (by simp)

theorem cut_deriv_bound (χ : Cut) : ∃ K : ℝ, 0 < K ∧ ∀ s, |deriv χ s| ≤ K := by
  obtain ⟨K,hK⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous (cut_deriv_cont χ)
  exact ⟨max 1 K, one_pos.trans_le (le_max_left _ _), fun s => (hK s).trans (le_max_right _ _)⟩

def cutBound (χ : Cut) : ℝ := (cut_deriv_bound χ).choose

theorem cutBound_pos (χ : Cut) : 0 < cutBound χ := (cut_deriv_bound χ).choose_spec.1

def blend (χ : Cut) (t a : ℝ) (f : Smooth) : Smooth where
  val s := a + (f.val s - a) * χ (s-t)
  slope s := f.slope s * χ (s-t) + (f.val s - a) * deriv χ (s-t)
  derivAt s := (((f.derivAt s).sub_const a).mul
    ((cut_deriv_at χ _).comp_sub_const s t)).const_add a
  cont := (f.cont.mul (χ.continuous.comp (continuous_id.sub continuous_const))).add
    ((f.continuous.sub continuous_const).mul
      ((cut_deriv_cont χ).comp (continuous_id.sub continuous_const)))

theorem blend_core (χ : Cut) (t a : ℝ) (f : Smooth) (hs : |s-t| ≤ χ.rIn) :
    (blend χ t a f).val s = f.val s := by
  have he := χ.one_of_mem_closedBall (x := s-t)
    (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hs)
  simp [blend, he]

theorem blend_core_slope (χ : Cut) (t a : ℝ) (f : Smooth) (hs : |s-t| < χ.rIn) :
    (blend χ t a f).slope s = f.slope s := by
  apply ((blend χ t a f).derivAt s).unique
  apply (f.derivAt s).congr_of_eventuallyEq
  filter_upwards [((continuous_id.sub (continuous_const (y := t))).abs.continuousAt.eventually_lt
    continuousAt_const hs)] with v hv
  exact blend_core _ _ _ _ hv.le

theorem blend_out (χ : Cut) (t a : ℝ) (f : Smooth) (hs : χ.rOut ≤ |s-t|) :
    (blend χ t a f).val s = a := by
  have he := χ.zero_of_le_dist (x := s-t)
    (by simpa only [Real.dist_eq,sub_zero] using hs)
  simp [blend, he]

theorem blend_out_slope (χ : Cut) (t a : ℝ) (f : Smooth) (hs : χ.rOut < |s-t|) :
    (blend χ t a f).slope s = 0 := by
  apply ((blend χ t a f).derivAt s).unique
  apply (hasDerivAt_const s a).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt
    ((continuous_id.sub (continuous_const (y := t))).abs.continuousAt) hs] with v hv
  exact blend_out _ _ _ _ hv.le

theorem blend_lower (χ : Cut) (t : ℝ) (ha : m ≤ a) (hf : m ≤ f.val s) :
    m ≤ (blend χ t a f).val s := by
  change m ≤ a + (f.val s-a) * χ (s-t)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (χ.le_one (x := s-t))),
    mul_nonneg (sub_nonneg.mpr hf) (χ.nonneg' (s-t))]

theorem blend_upper (χ : Cut) (t : ℝ) (ha : a ≤ m) (hf : f.val s ≤ m) :
    (blend χ t a f).val s ≤ m := by
  change a + (f.val s-a) * χ (s-t) ≤ m
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (χ.le_one (x := s-t))),
    mul_nonneg (sub_nonneg.mpr hf) (χ.nonneg' (s-t))]

theorem blend_bound (χ : Cut) (t : ℝ) (ha : |a| ≤ A)
    (hf : ∀ s, |s-t| ≤ χ.rOut → |f.val s| ≤ A) (s : ℝ) :
    |(blend χ t a f).val s| ≤ A := by
  rcases le_total χ.rOut |s-t| with h|h
  · rwa [blend_out _ _ _ _ h]
  · exact abs_le.mpr ⟨blend_lower χ t (abs_le.mp ha).1 (abs_le.mp (hf s h)).1,
      blend_upper χ t (abs_le.mp ha).2 (abs_le.mp (hf s h)).2⟩

theorem blend_slope_bound (χ : Cut) (t : ℝ) (ha : |a| ≤ A) (hL : 0 ≤ L)
    (hf : ∀ s, |s-t| ≤ χ.rOut → |f.val s| ≤ A)
    (hd : ∀ s, |s-t| ≤ χ.rOut → |f.slope s| ≤ L) (s : ℝ) :
    |(blend χ t a f).slope s| ≤ L + (A+A) * cutBound χ := by
  rcases lt_or_ge χ.rOut |s-t| with h|h
  · have := cutBound_pos χ
    have := (abs_nonneg _).trans ha
    rw [blend_out_slope _ _ _ _ h,abs_zero]
    positivity
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (χ.nonneg' (s-t)),abs_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans (hd _ h)
    · exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hf _ h) ha))
        ((cut_deriv_bound χ).choose_spec.2 _) (abs_nonneg _)
        (add_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans ha))

end Prescribe

end CyclicDelay
