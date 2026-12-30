module

public import Delay.Restart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Variation
variable {η : Arguments c} {f g : ℕ → Arguments c} {ν : ℕ → ℝ}
  {φ : ℕ → History c} {ψ : History c} {t : ℕ → ℝ} {s : ℝ}

theorem ClockConvergence.actual (h : ClockConvergence f η)
    (hn : Tendsto ν along (𝓝 0)) (ha : ∀ᶠ n in along, Actual (f n) (g n) (ν n)) :
    ClockConvergence g η := by
  intro i t u hu
  apply (h i hu).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hn
  filter_upwards [ha] with n he
  rw [dist_comm,Real.dist_eq]
  exact (he i).2 _

theorem ClockConvergence.observe_at (h : ClockConvergence f η)
    (ht : Tendsto t along (𝓝 s)) (hφ : Tendsto φ along (𝓝 ψ)) (i : Row c) :
    Tendsto (fun n => observe (f n) (t n) (φ n) i) along (𝓝 (observe η s ψ i)) := by
  let W (g : Arguments c) (r : ℝ) : Window c :=
    ⟨g.read (sender i) r-r,g.band (sender i) r⟩
  have hh : Tendsto (fun n => W (f n) (t n)) along (𝓝 (W η s)) :=
    tendsto_subtype_rng.mpr ((h (sender i) ht).sub ht)
  exact (tendsto_pi_nhds.mp (hφ.eval (tendsto_const_nhds (x := origin c))) i).prodMk_nhds
    (tendsto_pi_nhds.mp (hφ.eval hh) (sender i))

theorem separated_limit {δ : ℕ → ℝ} (h : ClockConvergence f η)
    (ht : Tendsto t along (𝓝 s)) (hφ : Tendsto φ along (𝓝 ψ))
    (hn : Tendsto ν along (𝓝 0)) (hd : Tendsto δ along (𝓝 0)) (hs : ¬ Adjacent η s ψ) :
    ∀ᶠ n in along, ∀ ξ, Actual (f n) ξ (ν n) → Separated (f n) ξ (δ n) (t n) (φ n) := by
  have : Nonempty (Arguments c) := ⟨η⟩
  apply along_all
  intro ξ
  by_cases hh : ∀ᶠ n in along, Actual (f n) (ξ n) (ν n)
  · have h' := h.actual hn hh
    have hδ := hd.mul hφ.norm
    rw [zero_mul] at hδ
    have he : ∀ᶠ n in along, Separated (f n) (ξ n) (δ n) (t n) (φ n) := by
      apply eventually_all.mpr
      intro i
      have hp : 0 < ‖observe η s ψ i‖ := norm_pos_iff.mpr fun hz => hs ⟨i,hz⟩
      filter_upwards [hδ.eventually_lt (h.observe_at ht hφ i).norm hp,
        hδ.eventually_lt (h'.observe_at ht hφ i).norm hp] with n hn hn'
      exact ⟨hn.le,hn'.le⟩
    exact he.mono fun _ he' _ => he'
  · exact (along_not.mp hh).mono fun _ hn he => (hn he).elim

end Asymptotic

open Variation Asymptotic

/-- A strong neighborhood in the fixed stricter test, and either a lower
level or a bound for all allowed pointwise observations. -/
structure Landing {p : Parameters} (w : Design c p) (η : Arguments c) (ρ ν ε : ℝ)
    (k : ℕ) (t : ℝ) (φ : History c) : Prop where
  ball : ∀ ψ, ‖ψ-φ‖ ≤ ε*‖φ‖ → w.Strict η ρ k t ψ
  ends : (∃ j < k, parity c j ∧ w.Strict η ρ j t φ) ∨
    ∀ ξ, Actual η ξ ν → Separated η ξ ε t φ

variable {p : Parameters} {η : Arguments c} {w : Design c p} {ρ ν ε ε' t : ℝ}
  {φ : History c} {k : ℕ}

theorem Landing.mono (h : Landing w η ρ ν ε k t φ) (he : ε' ≤ ε) :
    Landing w η ρ ν ε' k t φ := by
  have hl := mul_le_mul_of_nonneg_right he (norm_nonneg φ)
  exact ⟨fun ψ hp => h.ball _ (hp.trans hl),h.ends.imp_right fun hξ ξ ha i =>
    ⟨hl.trans (hξ ξ ha i).1,hl.trans (hξ ξ ha i).2⟩⟩

end CyclicDelay
