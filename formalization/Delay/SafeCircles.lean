module

public import Delay.TranslatedLimits
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Polynomial Asymptotics Bornology
variable {g f : ℂ → ℂ} {a b : ℂ} {p q : Polynomial ℂ} {d : ℝ}

open Asymptotic

theorem ExpForm.circles (h : ExpForm f a) (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ∃ r ∈ Ioo (0:ℝ) 1, ∀ w : ℂ, ‖w‖ = r → C ≤ ‖f (z+w)‖ := by
  by_contra! hn
  choose z hz using fun n : ℕ => hn (small n) (small_pos n)
  obtain ⟨d,b,g,hd,hg,hg',hl⟩ := h.normalize ha z
  rcases (hg.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with he|he
  · exact hg' ((show AnalyticOnNhd ℂ g univ from fun z _ => hg.analyticAt z).eq_of_eventuallyEq analyticOnNhd_const he)
  obtain ⟨e,he',hh⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨r,hr,hrt⟩ := exists_between (lt_min he' one_pos)
  choose w hw hb using fun n => hz n r ⟨hr,hrt.trans_le (min_le_right _ _)⟩
  obtain ⟨x,hx⟩ := bounded_limit (u := w) (C := r)
    (Eventually.of_forall fun n => (hw n).le)
  have hxr : ‖x‖ = r := tendsto_nhds_unique_of_eventuallyEq hx.norm tendsto_const_nhds
    (Eventually.of_forall hw)
  have hne : g x ≠ 0 := hh ⟨by
    rw [Metric.mem_ball,dist_zero_right,hxr];exact hrt.trans_le (min_le_left _ _),
    norm_pos_iff.mp (hr.trans_eq hxr.symm)⟩
  have hm := hd.norm.mul small_zero
  rw [mul_zero] at hm
  apply (norm_pos_iff.mpr hne).not_ge
  apply le_of_tendsto_of_tendsto ((hl w x hx).norm) hm
  exact Eventually.of_forall fun n => by
    simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (hb n).le (norm_nonneg _)

/-- Left half-plane growth, with a unit margin for the circles. -/
def SlowLeft (g : ℂ → ℂ) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ z : ℂ, z.re ≤ 1 → ‖g z‖ ≤ C * (1+‖z‖)^k

theorem ExpForm.polynomial_growth (h : ExpForm f a) (ha : a ≠ 0) (hg : Differentiable ℂ g)
    {D : ℝ} (hd : 0 < D) (hr : ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ D)
    (hs : SlowLeft (fun z => f z * g z)) :
    ∃ k : ℕ, g =O[cobounded ℂ] (fun z => z^k) := by
  obtain ⟨C,hc,hf⟩ := h.circles ha
  obtain ⟨k,K,hK,hg'⟩ := hs
  refine ⟨k,IsBigO.of_bound (max D (K*3^k/C)) ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1:ℝ))] with z hz
  rw [norm_pow]
  rcases le_total 0 z.re with h₁|h₁
  · exact (hr _ h₁).trans ((le_mul_of_one_le_right hd.le (one_le_pow₀ hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  obtain ⟨r,hr,hb⟩ := hf z
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.ball z r) Metric.isBounded_ball hg.diffContOnCl _
      (subset_closure (Metric.mem_ball_self hr.1))
  rw [frontier_ball _ hr.1.ne']
  intro y hy
  rw [Metric.mem_sphere,dist_eq_norm] at hy
  have hm := hb _ hy
  rw [add_sub_cancel] at hm
  have hy' := (Complex.abs_re_le_norm (y-z)).trans_eq hy
  rw [Complex.sub_re] at hy'
  have hle := hg' y (by linarith [le_abs_self (y.re-z.re),hr.2])
  rw [norm_mul] at hle
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm ‖g _‖]
  refine ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans hle).trans ?_
  rw [mul_assoc,← mul_pow]
  gcongr
  linarith [norm_sub_norm_le y z,hr.2]

theorem ExpForm.quotient_zero (h : ExpForm f a) (ha : a ≠ 0) (hg : Differentiable ℂ g)
    {D : ℝ} (hd : 0 < D) (hr : ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ D)
    (hs : SlowLeft (fun z => f z * g z))
    (hl : Tendsto (fun t : ℝ => g t) atTop (𝓝 0)) : ∀ z, g z = 0 := by
  obtain ⟨k,hk⟩ := h.polynomial_growth ha hg hd hr hs
  obtain ⟨p,_,hp⟩ := hg.exists_eq_polynomial_eval_of_isBigO_pow hk
  rw [hp] at hl ⊢
  have hdeg : p.degree ≤ 0 := by
    by_contra! hdeg
    exact not_tendsto_atTop_of_tendsto_nhds hl.norm (p.tendsto_norm_atTop hdeg norm_real_top)
  rw [eq_C_of_degree_le_zero hdeg] at hl ⊢
  simp only [eval_C] at hl ⊢
  exact fun _ => tendsto_nhds_unique tendsto_const_nhds hl

end Auto

end CyclicDelay
