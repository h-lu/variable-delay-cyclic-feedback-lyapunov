module

public import Delay.Continue

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic
variable {p : Parameters} {w : Design c p} {d : Data c} {s t ε ρ ν : ℝ} {φ : History c}
  {r : Tolerances w} {k : ℕ} {y : Curve c} {h : Control p d} {η ξ : Arguments c}
  {u : ℕ → History c}

theorem separated_limit_fixed (hu : Tendsto u along (𝓝 φ))
    (hh : ∀ᶠ n in along, Separated η ξ ε t (u n)) : Separated η ξ ε t φ := by
  intro i
  have ho (g : Arguments c) :
      Tendsto (fun n => observe g t (u n) i) along (𝓝 (observe g t φ i)) := by
    let v : Window c := ⟨g.read (sender i) t-t,g.band (sender i) t⟩
    exact (tendsto_pi_nhds.mp (hu.eval (tendsto_const_nhds (x := origin c))) i).prodMk_nhds
      (tendsto_pi_nhds.mp (hu.eval (tendsto_const_nhds (x := v))) (sender i))
  exact ⟨le_of_tendsto_of_tendsto (hu.norm.const_mul ε) (ho η).norm
    (hh.mono fun _ hn => (hn i).1),
    le_of_tendsto_of_tendsto (hu.norm.const_mul ε) (ho ξ).norm
    (hh.mono fun _ hn => (hn i).2)⟩

/-- Approximate any boundary point of the ball using the very same relative radius. -/
theorem Landing.limit (hc : Clocks η) (hr : 0 ≤ ρ) (hu : Tendsto u along (𝓝 φ)) (he : φ ≠ 0)
    (hh : ∀ᶠ n in along, Landing w η ρ ν ε k t (u n)) : Landing w η ρ ν ε k t φ := by
  have hp := norm_pos_iff.mpr he
  have closed {j : ℕ} {v : ℕ → History c} {ψ : History c} (hv : Tendsto v along (𝓝 ψ))
      (hh : ∀ᶠ n in along, w.Strict η ρ j t (v n)) : w.Strict η ρ j t ψ :=
    Test.limit (clock_constant hc) tendsto_const_nhds hv tendsto_const_nhds (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2)) hh
  constructor
  · intro ψ hψ
    have ht := hu.add ((hu.norm.div_const ‖φ‖).smul (tendsto_const_nhds (x := ψ-φ)))
    rw [div_self hp.ne',one_smul,add_sub_cancel] at ht
    apply closed ht
    filter_upwards [hh] with n hn
    apply hn.ball
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg (norm_nonneg _) hp.le)]
    apply (mul_le_mul_of_nonneg_left hψ (div_nonneg (norm_nonneg _) hp.le)).trans_eq
    rw [mul_left_comm,div_mul_cancel₀ _ hp.ne']
  · rcases along_or.mp (hh.mono fun _ hn => hn.ends) with hl|hl
    · have hv : ∀ᶠ n in along, ∃ j : Fin k, parity c j.val ∧ w.Strict η ρ j.val t (u n) := by
        filter_upwards [hl] with n hn
        obtain ⟨j,hj,hp,hg⟩ := hn
        exact ⟨⟨j,hj⟩,hp,hg⟩
      obtain ⟨j,hj⟩ := along_exists.mp hv
      exact Or.inl ⟨j.val,j.isLt,hj.exists.choose_spec.1,closed hu (hj.mono fun _ hn => hn.2)⟩
    · exact Or.inr fun ξ ha => separated_limit_fixed hu (hl.mono fun _ hn => hn ξ ha)

namespace Tolerances

theorem Reach.landing (hd : Admissible p r.ν d) (hk : k ≤ w.P)
    (hh : r.Reach d k s (segment y s)) (hy : h.run y s t) (ht : s+w.D ≤ t)
    (hne : segment y s ≠ 0) : Landing w d.η r.ρ d.ν r.ε k t (segment y t) := by
  obtain ⟨z,ψ,hz,hψ,he⟩ := hh.approx hd hk hy ((lt_add_of_pos_right _ w.Dpos).trans_le ht)
  apply Landing.limit hd.1 r.wide.le hψ (hh.nonzero hd hk hy hne)
  have hs : s+(w.L+w.waitEnd) < t := by unfold Design.D at ht; linarith
  filter_upwards [he,(hz.fst_nhds.add_const (w.L+w.waitEnd)).eventually_lt_const hs,
    hz.snd_nhds.eventually_ne hne] with n hn htn hnn
  exact hn.2.2 hnn htn.le

end Tolerances


end CyclicDelay
