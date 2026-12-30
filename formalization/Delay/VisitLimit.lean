module

public import Delay.PureLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic

def Escaping (u : ℕ → ℕ → ℕ) :=
  ∀ i j, i < j → Tendsto (fun n => u j n-u i n) along atTop

theorem Escaping.more {u : ℕ → ℕ → ℕ} (hu : Escaping u) {i j : ℕ} (h : i < j) :
    ∀ᶠ n in along, u i n < u j n :=
  ((hu i j h).eventually (eventually_gt_atTop 0)).mono fun _ hn => by omega

theorem Escaping.spaced {u : ℕ → ℕ → ℕ} (hu : Escaping u) :
    Sp.Spaced (fun i n => (u i n : ℂ)) := by
  intro i j hij
  apply (tendsto_natCast_atTop_atTop.comp (hu i j hij)).congr'
  filter_upwards [hu.more hij] with n hn
  rw [← Nat.cast_sub hn.le,Complex.norm_natCast]
  rfl

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {γ : ℝ} {u : ℕ → ℕ → ℕ}

def Weak (γ : ℝ) (φ : History c) :=
  ∃ t ∈ Icc 0 f.T, ∃ i,
    ‖observe f.η t (f.U t 0 φ) i‖ ≤ γ*‖f.U t 0 φ‖

theorem Weak.scale {f : Floquet c} (h : f.Weak γ φ) (a : ℝ) : f.Weak γ (a • φ) := by
  obtain ⟨t,ht,i,he⟩ := h
  refine ⟨t,ht,i,?_⟩
  rw [map_smul,observe_smul,norm_smul,norm_smul,mul_left_comm γ]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem weak_limit {x : ℕ → History c} (h : ∀ᶠ n in along, f.Weak γ (x n))
    (hx : Tendsto x along (𝓝 φ)) : f.Weak γ φ := by
  obtain ⟨t,ht⟩ := along_choice h
  have hp := ht.mono fun _ hn => hn.1
  obtain ⟨s,hs,he⟩ := compact_limit isCompact_Icc hp
  have hi := f.fixed_start he hx (hp.mono fun _ hn => hn.1)
  obtain ⟨i,hh⟩ := along_exists.mp (ht.mono fun _ hn => hn.2)
  exact ⟨s,hs,i,le_of_tendsto_of_tendsto (f.clock.observe_at he hi i).norm
    (hi.norm.const_mul _) hh⟩

def Protects (γ : ℝ) :=
  ∀ ρ ∈ f.rates, ∀ s, ∀ φ ∈ modulusSpace .ordinary (f.M s) ρ,
      ∀ i, 2*γ*‖φ‖ ≤ ‖observe f.η s φ i‖

theorem weak_absurd (hg : 0 < γ) (h : f.Protects γ) (hr : ρ ∈ f.rates)
    (hx : φ ∈ modulusSpace .ordinary (f.M 0) ρ) (hne : φ ≠ 0) (hh : f.Weak γ φ) : False := by
  obtain ⟨t,ht,i,hi⟩ := hh
  have hw := (h ρ hr t _ (f.modulus ht.1 hx) i).trans hi
  have hx' := (f.slice one_pos 0).modulus_high hr.1 hx
  obtain ⟨C,_,hc⟩ := f.bounded_inverse one_pos f.T
  have hu := hc 0 t ht.1 (by simpa using ht.2) φ hx'
  have he : f.U t 0 φ ≠ 0 := by
    intro he
    rw [he,norm_zero,mul_zero] at hu
    exact hne (norm_le_zero_iff.mp hu)
  linarith [mul_pos hg (norm_pos_iff.mpr he)]

theorem double_projection (hr : 0 < r) (hu : Escaping u)
    {x : ℕ → History c} {a : ℕ → ℕ → ℝ} {y : ℕ → History c}
    (hy : ∀ i, Tendsto (fun n => a i n • (f.A 0^u i n) (x n)) along (𝓝 (y i)))
    (hz : Tendsto y along (𝓝 φ)) : f.P r 0 φ = 0 ∨ f.P r 0 φ = φ := by
  by_cases he : f.P r 0 φ = 0
  · exact Or.inl he
  have hp := (f.P r 0).continuous.continuousAt.tendsto.comp hz
  obtain ⟨i,hi⟩ := (hp.eventually_ne he).exists
  have hi' := (f.P r 0).continuous.continuousAt.tendsto.comp (hy i)
  have hh : ∀ᶠ j in along, f.P r 0 (y j) = y j := by
    filter_upwards [(eventually_gt_atTop i).filter_mono along_le] with j hj
    apply (f.dynamics_limit hr (hu i j hj) (hy i) (hy j) ?_).resolve_left hi
    filter_upwards [hu.more hj,hi'.eventually_ne hi] with n hn ha
    have hne : a i n ≠ 0 := by
      intro hn'
      apply ha
      simp [hn']
    refine ⟨a j n/a i n,?_⟩
    rw [map_smul,smul_smul,div_mul_cancel₀ _ hne,← mul_apply_eq_comp,← pow_add,
      Nat.sub_add_cancel hn.le]
  exact Or.inr (tendsto_nhds_unique hp (hz.congr' (hh.mono fun _ h => h.symm)))

end Floquet


end CyclicDelay
