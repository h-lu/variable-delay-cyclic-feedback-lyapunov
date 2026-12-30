module

public import Delay.Bundles

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic

theorem Asymptotic.finite_eventual {X : Type} {s : Set X} (hs : s.Finite)
    {u : ℕ → X} (hu : ∀ᶠ n in along, u n ∈ s) :
    ∃ x ∈ s, ∀ᶠ n in along, u n = x := by
  have := hs.fintype
  have he : ∀ᶠ n in along, ∃ x : s, u n = x := hu.mono fun _ hn => ⟨⟨_,hn⟩,rfl⟩
  obtain ⟨x,h⟩ := along_exists.mp he
  exact ⟨x.val,x.property,h⟩

theorem norm_unit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {S T : ℕ → ℝ} {x : ℕ → History c}

theorem clock : ClockConvergence (fun _ => f.η) f.η :=
  fun i _ _ hu => (f.per.continuous_read i).continuousAt.tendsto.comp hu

theorem periodic_obs (i : Row c) (φ : History c) :
    Function.Periodic (fun t => observe f.η t φ i) f.T := f.per.observe φ i

theorem test (h : SpectralTest k f.η f.T f.M) (hr : 1 ≤ ρ)
    (hx : φ ∈ modulusSpace k (f.M s) ρ) (hne : φ ≠ 0) : ¬ Adjacent f.η s φ := by
  obtain ⟨u,hu,n,rfl⟩ := phase s f.Tpos
  rw [f.perM.int_mul n u] at hx
  rintro ⟨i,hi⟩
  exact hne (h _ hu _ hr i φ hx (((f.periodic_obs i φ).int_mul n u).symm.trans hi))

theorem unit_margin (h : SpectralTest k f.η f.T f.M) :
    ∀ᶠ n in along, ∀ ρ ∈ f.rates, ∀ s ∈ Icc 0 f.T, ∀ φ ∈ modulusSpace k (f.M s) ρ,
      ‖φ‖ = 1 → ∀ ξ, Actual f.η ξ (small n) → Separated f.η ξ (small n) s φ := by
  apply along_all
  intro ρ
  by_cases hr : ∀ᶠ n in along, ρ n ∈ f.rates
  · obtain ⟨R,hR,he⟩ := finite_eventual f.finite_rates hr
    have hh : ∀ᶠ n in along, ∀ s ∈ Icc 0 f.T, ∀ φ ∈ modulusSpace k (f.M s) R,
        ‖φ‖ = 1 → ∀ ξ, Actual f.η ξ (small n) → Separated f.η ξ (small n) s φ := by
      apply compact_all isCompact_Icc
      intro s hs S ht hp
      apply along_all
      intro x
      by_cases hg : ∀ᶠ n in along, x n ∈ modulusSpace k (f.M (S n)) R ∧ ‖x n‖ = 1
      · have hr' : 0 < R := one_pos.trans_le hR.1
        obtain ⟨φ,_,hx⟩ := f.high_limit hr' ht hp (x := x) (R := 1)
          (hg.mono fun n hn => ⟨(f.slice hr' _).modulus_high le_rfl hn.1,hn.2.le⟩)
        have hφ := f.group_limit hr' ht hx hp (hg.mono fun _ hn => hn.1)
        have hne : φ ≠ 0 := norm_ne_zero_iff.mp (by
          rw [tendsto_nhds_unique hx.norm (tendsto_const_nhds.congr'
            (hg.mono fun _ hn => hn.2.symm))]; exact one_ne_zero)
        exact (separated_limit f.clock ht hx small_zero small_zero (f.test h hR.1 hφ hne)).mono
          fun _ hn _ _ => hn
      exact (along_not.mp hg).mono fun _ hn h₁ h₂ => (hn ⟨h₁,h₂⟩).elim
    filter_upwards [he,hh] with n hn hn' _
    rwa [hn]
  exact (along_not.mp hr).mono fun _ hn he => (hn he).elim

theorem group_margin (h : SpectralTest k f.η f.T f.M) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ ρ ∈ f.rates, ∀ s, ∀ φ ∈ modulusSpace k (f.M s) ρ,
      ∀ i, γ*‖φ‖ ≤ ‖observe f.η s φ i‖ := by
  obtain ⟨n,hn⟩ := (f.unit_margin h).exists
  refine ⟨_,small_pos n,fun ρ hρ s φ hφ i => ?_⟩
  obtain ⟨u,hu,m,rfl⟩ := phase s f.Tpos
  rw [f.perM.int_mul m u] at hφ
  rw [show observe f.η (u+m*f.T) φ i = _ from (f.periodic_obs i φ).int_mul m u]
  by_cases hz : φ = 0
  · rw [hz,norm_zero,mul_zero]
    exact norm_nonneg _
  have ha : Actual f.η f.η (small n) :=
    fun j => ⟨f.per.measurable j,fun t => by simpa using (small_pos n).le⟩
  exact (Separated.unscale (inv_ne_zero (norm_ne_zero_iff.mpr hz))
    (hn _ hρ _ hu _ (Submodule.smul_mem _ _ hφ) (norm_unit hz) _ ha) i).1

end Floquet


end CyclicDelay
