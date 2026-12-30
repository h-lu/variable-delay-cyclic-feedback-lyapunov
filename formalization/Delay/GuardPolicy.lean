module

public import Delay.GuardBridge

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

variable {ν δ α : ℝ} {x y : Curve c} {ξ : Arguments c} {e : Signal c}
variable {H B K D ε L : ℝ}

def levels := insert 1 f.rates
theorem finite_levels : f.levels.Finite := f.finite_rates.insert _
theorem first_level : 1 ∈ f.levels := mem_insert _ _
theorem level_le {f : Floquet c} (hr : r ∈ f.levels) : 1 ≤ r := by
  rcases hr with he|h
  · exact le_of_eq he.symm
  · exact h.1

theorem level_pos {f : Floquet c} (hr : r ∈ f.levels) : 0 < r :=
  one_pos.trans_le (level_le hr)

def threshold (ε : ℝ) := 3+1/ε

theorem threshold_gt (he : 0 < ε) : 2 < threshold ε := by
  unfold threshold
  linarith [one_div_pos.mpr he]

def ReturnTo (r H K δ D ε : ℝ) :=
  ∀ ν ∈ Icc 0 δ, ∀ x s t, f.Run ν x s t → t = s+D →
    ‖segment x s‖ ≤ H*‖f.P r s (segment x s)‖ → Relaxed (segment x s) K δ →
      f.Near r ε t (segment x t)

theorem ReturnTo.weaken {f : Floquet c} (h : f.ReturnTo r H K δ D ε) (ha : a ≤ δ) :
    f.ReturnTo r H K a D ε :=
  fun _ hn _ _ _ hx ht hi hl => h _ ⟨hn.1,hn.2.trans ha⟩ _ _ _ hx ht hi (Relax hl ha)

structure Policy (ε : ℝ) where
  H : ℝ
  L : ℝ
  δ : ℝ
  D : ℝ
  small : ε ∈ Ioc 0 1
  large : threshold ε ≤ H
  one : 1 ≤ L
  tol : δ ∈ Ioc 0 1
  long : 2*c.r ≤ D
  bound : ∀ r ∈ f.levels, ∀ s x, ‖f.P r s x‖ ≤ L*‖x‖
  bridge : ∀ r ∈ f.levels, f.Bridge r (threshold ε) H (f.J*(H*L)) δ (2*D)
  ret : ∀ r ∈ f.levels, f.ReturnTo r H (f.J*(H*L)) δ D ε

theorem proj_uniform :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ r ∈ f.levels, ∀ s x, ‖f.P r s x‖ ≤ L*‖x‖ := by
  have he : ∀ᶠ L : ℝ in atTop, ∀ r ∈ f.levels, ∀ s x, ‖f.P r s x‖ ≤ L*‖x‖ := by
    apply (eventually_all_finite f.finite_levels).mpr
    intro r hr
    obtain ⟨C,_,hc⟩ := f.proj_bound (level_pos hr)
    filter_upwards [eventually_ge_atTop C] with L hL s x
    exact (hc _ _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  exact ((eventually_ge_atTop 1).and he).exists

theorem bridge_uniform (hB : 0 < B) :
    ∃ H : ℝ, B ≤ H ∧ ∀ r ∈ f.levels, ∀ K ≥ (0:ℝ), ∀ D : ℝ,
      ∃ δ ∈ Ioc (0 : ℝ) 1, f.Bridge r B H K δ D := by
  have he : ∀ᶠ H : ℝ in atTop, ∀ r ∈ f.levels, ∀ K ≥ (0:ℝ), ∀ D : ℝ,
      ∃ δ ∈ Ioc (0 : ℝ) 1, f.Bridge r B H K δ D := by
    apply (eventually_all_finite f.finite_levels).mpr
    intro r hr
    obtain ⟨C,_,hc⟩ := f.short (level_pos hr) hB
    filter_upwards [eventually_ge_atTop C] with H hH K hK D
    obtain ⟨δ,hδ,hh⟩ := hc K hK D
    exact ⟨δ,hδ,Bridge.weaken hh le_rfl hH⟩
  exact ((eventually_ge_atTop B).and he).exists

theorem return_uniform (hH : 0 < H) (hk : 0 ≤ K) (he : ε ∈ Ioc 0 1) :
    ∃ D : ℝ, 2*c.r ≤ D ∧ ∀ r ∈ f.levels,
      ∃ δ ∈ Ioc (0 : ℝ) 1, f.ReturnTo r H K δ D ε := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ r ∈ f.levels,
      ∃ δ ∈ Ioc (0 : ℝ) 1, f.ReturnTo r H K δ (n*f.T) ε :=
    (eventually_all_finite f.finite_levels).mpr fun r hr =>
      f.near_long (level_pos hr) hH hk he
  obtain ⟨n,hn,h⟩ := (hh.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*c.r/f.T)))).exists
  exact ⟨_,(div_le_iff₀ f.Tpos).mp h,hn⟩

theorem make (he : ε ∈ Ioc 0 1) : Nonempty (f.Policy ε) := by
  obtain ⟨L,hL,hl⟩ := f.proj_uniform
  have hp : 0 < threshold ε := (by norm_num : (0:ℝ)<2).trans (threshold_gt he.1)
  obtain ⟨H,hH,hh⟩ := f.bridge_uniform hp
  let K := f.J*(H*L)
  have hK : 0 ≤ K := mul_nonneg f.Jpos.le (mul_nonneg (hp.trans_le hH).le (zero_le_one.trans hL))
  obtain ⟨D,hD,hd⟩ := f.return_uniform (hp.trans_le hH) hK he
  have hy : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ f.levels,
      f.Bridge r (threshold ε) H K δ (2*D) ∧ f.ReturnTo r H K δ D ε := by
    apply (eventually_all_finite f.finite_levels).mpr
    intro r hr
    obtain ⟨a,ha,ha'⟩ := hh r hr _ hK (2*D)
    obtain ⟨b,hb,hb'⟩ := hd r hr
    filter_upwards [Ioc_mem_nhdsGT ha.1,Ioc_mem_nhdsGT hb.1] with δ h₁ h₂
    exact ⟨ha'.weaken h₁.2 le_rfl,hb'.weaken h₂.2⟩
  obtain ⟨δ,hδ,h⟩ := (hy.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos))).exists
  exact ⟨⟨H,L,δ,D,he,hH,hL,h,hD,hl,fun r hr => (hδ r hr).1,fun r hr => (hδ r hr).2⟩⟩

end Floquet


end CyclicDelay
