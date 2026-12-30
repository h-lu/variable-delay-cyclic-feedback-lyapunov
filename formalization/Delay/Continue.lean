module

public import Delay.Reach

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic Variation
variable {p : Parameters} {w : Design c p} {d : Data c} {s t B : ℝ} {φ : History c}
  {r : Tolerances w} {k : ℕ} {y : Curve c} {h : Control p d}

namespace Tolerances

theorem Raw.continue_run (hd : Admissible p r.ν d) (hk : k ≤ w.P)
    (hh : r.Raw d k s (segment y s)) (hy : h.run y s t) :
    r.Raw d k t (segment y t) ∧
    (∀ B, t-s ≤ B+1 → r.gain B*‖segment y s‖ ≤ ‖segment y t‖) ∧
    (segment y s ≠ 0 → s+(w.L+w.waitEnd) ≤ t →
      Landing w d.η r.ρ d.ν r.ε k t (segment y t)) := by
  obtain ⟨g,x,a,ha,hx,hw,he⟩ := hh
  obtain ⟨z,hz,hza,hzs,hzt⟩ := g.concatenate h hd (hx s ha) hy he
  have hw' : w.Wide d.η r.ρ k a (segment z a) := by rwa [hza]
  refine ⟨⟨g.splice h s,z,a,ha.trans hy.1,hz,hw',hzt⟩,?_⟩
  by_cases hm : segment y s = 0
  · exact ⟨fun _ _ => by simp [hm],fun hn => (hn hm).elim⟩
  have hb : Base r ((g.splice h s).trial hd) z k a :=
    ⟨hd.2.2.2.2.1,hk,hz,hw',fun hh => hm (hzs.symm.trans
      (((g.splice h s).bounds hd).zero_terminal (hz s ha) hh))⟩
  refine ⟨fun B hl => ?_,fun _ ht => ?_⟩
  · rw [← hzs,← hzt]
    exact lower hb ha hy.1 hl
  · rw [← hzt]
    exact hb.terminal (by linarith)

theorem gain_le (r : Tolerances w) (B : ℝ) : r.gain B ≤ 1 := by
  apply (div_le_iff₀ (grow_pos _ _)).mpr
  rw [one_mul]
  have he : 1 ≤ Real.exp (2*(4*p.bounds.M)*w.L) :=
    Real.one_le_exp_iff.mpr (by have := p.bounds.pos; have := w.Lpos; positivity)
  exact (pow_le_one₀ (lt_min r.bridge one_pos).le (min_le_right _ _)).trans
    (by unfold grow; linarith)

/-- Use the very same continuation for the converging starting histories. -/
theorem Reach.approx (hd : Admissible p r.ν d) (hk : k ≤ w.P)
    (hh : r.Reach d k s (segment y s)) (hy : h.run y s t) (hst : s < t) :
    ∃ (z : ℕ → ℝ × History c) (ψ : ℕ → History c),
      Tendsto z along (𝓝 (s,segment y s)) ∧ Tendsto ψ along (𝓝 (segment y t)) ∧
      ∀ᶠ n in along, r.Raw d k t (ψ n) ∧
        (∀ B, t-(z n).1 ≤ B+1 → r.gain B*‖(z n).2‖ ≤ ‖ψ n‖) ∧
        ((z n).2 ≠ 0 → (z n).1+(w.L+w.waitEnd) ≤ t →
          Landing w d.η r.ρ d.ν r.ε k t (ψ n)) := by
  obtain ⟨z,hz,he⟩ := of_closure hh
  choose x hi hx using fun n => (h.bounds hd).exists_forward (z n).1 (z n).2
  have hφ : Tendsto (fun n => segment (x n) (z n).1) along (𝓝 (segment y s)) := by
    simp_rw [hi]; exact he.snd_nhds
  refine ⟨z,fun n => segment (x n) t,he,
    (h.bounds hd).continue_at he.fst_nhds hst hx hy hφ,?_⟩
  filter_upwards [he.fst_nhds.eventually_lt_const hst] with n hn
  have hh' : r.Raw d k (z n).1 (segment (x n) (z n).1) := by rw [hi]; exact hz n
  simpa only [hi] using hh'.continue_run hd hk (hx n t hn.le)

theorem Reach.step (hd : Admissible p r.ν d) (hk : k ≤ w.P)
    (hh : r.Reach d k s (segment y s)) (hy : h.run y s t) :
    r.Reach d k t (segment y t) ∧
      ∀ B, t-s ≤ B → r.gain B*‖segment y s‖ ≤ ‖segment y t‖ := by
  rcases hy.1.eq_or_lt with rfl|hst
  · exact ⟨hh,fun B _ => mul_le_of_le_one_left (norm_nonneg _) (r.gain_le B)⟩
  obtain ⟨z,ψ,hz,hψ,he⟩ := hh.approx hd hk hy hst
  refine ⟨mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds hψ)
    (he.mono fun _ hn => hn.1),fun B hl => ?_⟩
  apply le_of_tendsto_of_tendsto (hz.snd_nhds.norm.const_mul (r.gain B)) hψ.norm
  filter_upwards [he,(hz.fst_nhds.const_sub t).eventually_lt_const
    (hl.trans_lt (lt_add_one _))] with n hn hh
  exact hn.2.1 B hh.le

theorem Reach.nonzero (hd : Admissible p r.ν d) (hk : k ≤ w.P)
    (hh : r.Reach d k s (segment y s)) (hy : h.run y s t) (hne : segment y s ≠ 0) :
    segment y t ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (r.gain_pos (t-s)) (norm_pos_iff.mpr hne)).trans_le
    ((hh.step hd hk hy).2 _ le_rfl))

end Tolerances


end CyclicDelay
