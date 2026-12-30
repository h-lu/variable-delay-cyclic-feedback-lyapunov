module

public import Delay.GuardEntry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {S T : ℕ → ℝ} {x : ℕ → History c}
variable {H B K D ε L : ℝ}

theorem last_group (hr : r ∈ f.levels) (hx : f.P r s φ = φ)
    (hh : ∀ a ∈ f.levels, r < a → f.P a s φ = 0) :
    φ ∈ modulusSpace .generalized (f.M s) r := by
  let S := {a ∈ f.levels | r < a}
  have hs : S.Finite := f.finite_levels.sep _
  have he (μ : ℂ) (hμ : HasEigenvalue (f.M s).toLinearMap μ)
      (h : r < ‖μ‖) : ‖μ‖ ∈ S :=
    ⟨mem_insert_of_mem _ (f.rate s ((level_le hr).trans h.le) hμ),h⟩
  rcases S.eq_empty_or_nonempty with hS|hS
  · apply (f.slice (level_pos hr) s).induct hx (p := fun y =>
      y ∈ modulusSpace .generalized (f.M s) r)
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    rintro _ h ⟨μ,hμ,rfl⟩ y hy
    rcases h.eq_or_lt with h|h
    · rwa [h]
    · exact False.elim (hS ▸ he μ hμ h : ‖μ‖ ∈ (∅ : Set ℝ))
  obtain ⟨a,ha,hm⟩ := hs.isCompact.exists_isMinOn hS continuous_id.continuousOn
  have hg (μ : ℂ) (hμ : HasEigenvalue (f.M s).toLinearMap μ)
      (h : r ≤ ‖μ‖) (hl : ‖μ‖ < a) : ‖μ‖ = r :=
    le_antisymm (le_of_not_gt fun ht => hl.not_ge (hm (he _ hμ ht))) h
  have hp := (f.slice (level_pos hr) s).band (f.slice (level_pos ha.1) s) hg hx
  have ha' : proj (f.M s) a φ = 0 := hh _ ha.1 ha.2
  rwa [ha',sub_zero] at hp

def Ready (r ε s : ℝ) (φ : History c) :=
  f.Near r ε s φ ∧ ∀ a ∈ f.levels, r < a → ‖f.P a s φ‖ ≤ ε*‖φ‖

theorem Ready.scale {f : Floquet c} (h : f.Ready r ε s φ) (α : ℝ) :
    f.Ready r ε s (α • φ) := by
  constructor
  · unfold Near
    rw [map_smul,← smul_sub,norm_smul,norm_smul,mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)
  intro a ha he
  rw [map_smul,norm_smul,norm_smul,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (h.2 _ ha he) (norm_nonneg _)

theorem ready_limit (hr : r ∈ f.levels)
    (hs : Tendsto S along (𝓝 s)) (hp : ∀ᶠ n in along, S n ∈ Icc 0 f.T)
    (hx : ∀ᶠ n in along, ‖x n‖ = 1 ∧ f.Ready r (small n) (S n) (x n)) :
    ∃ φ ∈ modulusSpace .generalized (f.M s) r, φ ≠ 0 ∧ Tendsto x along (𝓝 φ) := by
  have hr' := level_pos hr
  obtain ⟨C,_,hc⟩ := f.proj_bound hr'
  let y := fun n => f.P r (S n) (x n)
  have hl : ∀ᶠ n in along, f.P r (S n) (y n) = y n ∧ ‖y n‖ ≤ C := by
    filter_upwards [hx] with n hn
    exact ⟨f.idem hr' _ _,by simpa only [hn.1,mul_one] using hc (S n) (x n)⟩
  obtain ⟨φ,hφ,hy⟩ := f.high_limit hr' hs hp hl
  have ht : Tendsto x along (𝓝 φ) := by
    apply hy.congr_dist
    have hd := small_zero.mul hy.norm
    rw [zero_mul] at hd
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hx.mono fun n hn => by rw [dist_comm,dist_eq_norm]; exact hn.2.1) hd
  have he : ‖φ‖ = 1 := tendsto_nhds_unique ht.norm
    (tendsto_const_nhds.congr' (hx.mono fun _ hn => hn.1.symm))
  refine ⟨φ,f.last_group hr hφ ?_,norm_ne_zero_iff.mp (he ▸ one_ne_zero),ht⟩
  intro a ha h
  apply norm_le_zero_iff.mp
  have hd := small_zero.mul ht.norm
  rw [zero_mul] at hd
  exact le_of_tendsto_of_tendsto (f.jointP (level_pos ha) hs ht).norm hd
    (hx.mono fun _ hn => hn.2.2 _ ha h)

theorem margin_phase (h : SpectralTest .generalized f.η f.T f.M) :
    ∀ᶠ n in along, ∀ r ∈ f.levels, ∀ s ∈ Icc 0 f.T, ∀ φ : History c, ‖φ‖ = 1 →
      f.Ready r (small n) s φ → ∀ ξ, Actual f.η ξ (small n) →
        Separated f.η ξ (small n) s φ := by
  apply (eventually_all_finite f.finite_levels).mpr
  intro r hr
  apply compact_all isCompact_Icc
  intro s _ S hs hp
  apply along_all
  intro x
  by_cases hx : ∀ᶠ n in along, ‖x n‖ = 1 ∧ f.Ready r (small n) (S n) (x n)
  · obtain ⟨φ,hφ,hne,ht⟩ := f.ready_limit hr hs hp hx
    exact (separated_limit f.clock hs ht small_zero small_zero
      (f.test h (level_le hr) hφ hne)).mono fun _ hn _ _ => hn
  exact (along_not.mp hx).mono fun _ hn ha hb => (hn ⟨ha,hb⟩).elim

end Floquet


end CyclicDelay
