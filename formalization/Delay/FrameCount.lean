module

public import Delay.Frame

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic.Frame
open Variation

variable {f : ℕ → Arguments c} {x : ℕ → Curve c} {t u ρ : ℕ → ℝ}
  {η : Arguments c} {y : Curve c} {i : Row c} {v s C D : ℝ} {k : ℕ}
  (h : Frame f x t η y s)
include h

theorem keep (hρ : Tendsto ρ along (𝓝 C)) (hc : 0 ≤ C)
    {p : Sample c} (hp : p ∈ retained η C y s) :
    ∀ᶠ n in along,
      project (f n) (commonTime c (t n)) (x n) p ∈ retained (f n) (ρ n) (x n) (t n) ∧
      0 < (project (f n) (commonTime c (t n)) (x n) p).value*p.value := by
  obtain ⟨hv,he,hh⟩ := retained_valid hp
  have ht := h.path.row p.row (h.clamp hv)
  have hx : 0 < |p.value| := (mul_nonneg hc (norm_nonneg _)).trans_lt hh
  simp only [← he] at ht
  filter_upwards [(hρ.mul h.norm).eventually_lt ht.abs hh,
    (ht.mul_const p.value).eventually_const_lt (mul_self_pos.mpr (abs_pos.mp hx))] with n hn hn'
  exact ⟨⟨⟨clamped_mem (common_feasible (f n) (t n)) p,rfl⟩,hn⟩,hn'⟩

theorem count_lower (hρ : Tendsto ρ along (𝓝 C)) (hc : 0 ≤ C) {N : ℕ∞}
    (hN : ∀ᶠ n in along, trimmedCount (f n) (ρ n) (t n) (segment (x n) (t n)) ≤ N) :
    trimmedCount η C s (segment y s) ≤ N := by
  rw [trimmed_eq]
  apply count_finite_test
  intro A hA ha
  obtain ⟨n,hn,he⟩ := (hN.and (hA.eventually_all.mpr fun _ hp => h.keep hρ hc (ha hp))).exists
  rw [trimmed_eq] at hn
  apply le_trans _ hn
  apply count_compare
  intro j _ hj
  exact hj.pull (project (f n) (commonTime c (t n)) (x n)) (fun _ hp => (he _ hp).1)
    (fun _ hp => (he _ hp).2) (fun _ _ _ _ ho => project_order _ _ _ ho)

omit h in
theorem clamp_back (hv : v ∈ Icc (η.read i s) s) (hu : Tendsto u along (𝓝 v)) :
    Tendsto (fun n => min s (max (η.read i s) (u n))) along (𝓝 v) := by
  have hh := (tendsto_const_nhds (x := s)).min ((tendsto_const_nhds (x := η.read i s)).max hu)
  rwa [max_eq_right hv.1,min_eq_right hv.2] at hh

theorem kept_back (hρ : Tendsto ρ along (𝓝 C)) (hc : 0 ≤ D) (hD : D < C) (hy : segment y s ≠ 0)
    (i : Row c) :
    ∀ᶠ n in along, ∀ u ∈ Icc ((f n).read i (t n)) (t n),
      ρ n*‖segment (x n) (t n)‖ < |x n u i| →
      D*‖segment y s‖ < |y (min s (max (η.read i s) u)) i| ∧
        0 < y (min s (max (η.read i s) u)) i*x n u i := by
  apply along_all
  intro u
  by_cases hu : ∀ᶠ n in along, u n ∈ Icc ((f n).read i (t n)) (t n) ∧
      ρ n*‖segment (x n) (t n)‖ < |x n (u n) i|
  · obtain ⟨v,hv,he⟩ := h.limit_time (u := u) (i := i) (hu.mono fun _ hn => hn.1)
    have hx := h.path.row i he
    have ht := (continuous_coord y i).continuousAt.tendsto.comp (clamp_back hv he)
    have hh := le_of_tendsto_of_tendsto (hρ.mul h.norm) hx.abs (hu.mono fun _ hn => hn.2.le)
    have hlt := (mul_lt_mul_of_pos_right hD (norm_pos_iff.mpr hy)).trans_le hh
    have hp := (mul_nonneg hc (norm_nonneg _)).trans_lt hlt
    filter_upwards [ht.abs.eventually_const_lt hlt,(ht.mul hx).eventually_const_lt
      (mul_self_pos.mpr (abs_pos.mp hp))] with n h1 h2
    exact fun _ _ => ⟨h1,h2⟩
  · filter_upwards [along_not.mp hu] with n hn
    exact fun h₁ h₂ => (hn ⟨h₁,h₂⟩).elim

theorem count_upper (hρ : Tendsto ρ along (𝓝 C)) (hc : 0 ≤ D) (hD : D < C) (hy : segment y s ≠ 0) :
    ∀ᶠ n in along, trimmedCount (f n) (ρ n) (t n) (segment (x n) (t n)) ≤
      trimmedCount η D s (segment y s) := by
  filter_upwards [eventually_all.mpr (h.kept_back hρ hc hD hy)] with n hn
  rw [trimmed_eq,trimmed_eq]
  have hp (p : Sample c) (hs : p ∈ retained (f n) (ρ n) (x n) (t n)) :
      project η (commonTime c s) y p ∈ retained η D y s ∧
      0 < (project η (commonTime c s) y p).value*p.value := by
    obtain ⟨hv,he,hh⟩ := retained_valid hs
    rw [he] at hh ⊢
    exact ⟨⟨⟨clamped_mem (common_feasible η s) p,rfl⟩,(hn p.row _ hv hh).1⟩,(hn p.row _ hv hh).2⟩
  apply count_compare
  intro j _ hj
  exact hj.pull (project η (commonTime c s) y) (fun _ hs => (hp _ hs).1)
    (fun _ hs => (hp _ hs).2) (fun _ _ _ _ ho => project_order _ _ _ ho)

end Asymptotic.Frame

end CyclicDelay
