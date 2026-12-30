module

public import Delay.FixedControls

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

def Guard (ν r H s : ℝ) (φ : History c) : Prop :=
  ∀ x t, f.Run ν x s t → segment x s = φ →
    ∀ u ∈ Icc s t, t-u < 2*c.r → ‖segment x u‖ ≤ H*‖f.P r t (segment x t)‖

namespace Guard
variable {f}

theorem now (h : f.Guard ν r H s φ) (hn : 0 ≤ ν) :
    ‖φ‖ ≤ H*‖f.P r s φ‖ := by
  obtain ⟨x,hx,hf,_⟩ := f.rep.trajectory s φ
  have hh := h _ s (f.exact_run hn (hf s le_rfl)) hx s ⟨le_rfl,le_rfl⟩ (by linarith [c.hr])
  rwa [hx] at hh

theorem flow (h : f.Guard ν r H s (segment x s)) (hn : ν ∈ Icc 0 1)
    (hx : f.Run ν x s t) : f.Guard ν r H t (segment x t) := by
  intro y b hy he u hu hbu
  obtain ⟨g,hg⟩ := hx
  obtain ⟨w,hw⟩ := hy
  obtain ⟨z,hz,hza,hzu⟩ := g.join w hn hg hw he.symm
  rw [← hzu _ hu,← hzu b (right_mem_Icc.mpr hw.1)]
  exact h z b ⟨_,hz⟩ hza u ⟨hg.1.trans hu.1,hu.2⟩ hbu

theorem scale (h : f.Guard ν r H s φ) (ha : α ≠ 0) :
    f.Guard ν r H s (α • φ) := by
  intro y t hy he u hu htu
  have hh := h _ _ (hy.scale α⁻¹) (by rw [segment_smul,he,inv_smul_smul₀ ha]) u hu htu
  rw [segment_smul,segment_smul,map_smul,norm_smul,norm_smul,mul_left_comm H] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr (inv_ne_zero ha))

theorem smul_iff (ha : α ≠ 0) : f.Guard ν r H s (α • φ) ↔ f.Guard ν r H s φ := by
  refine ⟨fun h => ?_,fun h => h.scale ha⟩
  simpa only [inv_smul_smul₀ ha] using h.scale (inv_ne_zero ha)

theorem zero (hn : ν ∈ Icc 0 1) (r H s : ℝ) : f.Guard ν r H s 0 := by
  intro x t hx hz u hu _
  rw [hx.zero hn hz,(hx.restrict le_rfl hu.1 hu.2).zero hn hz,map_zero,norm_zero,mul_zero]

theorem closed (f : Floquet c) (hn : ν ∈ Icc 0 1) (hr : 0 < r) (H : ℝ) :
    IsClosed {z : ℝ × History c | f.Guard ν r H z.1 z.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨s,φ⟩ hp
  obtain ⟨Z,hZ,he⟩ := of_closure hp
  let S n := (Z n).1
  let Y n := (Z n).2
  have hs : Tendsto S along (𝓝 s) := he.fst_nhds
  have hy : Tendsto Y along (𝓝 φ) := he.snd_nhds
  have hh (n : ℕ) : f.Guard ν r H (S n) (Y n) := hZ n
  intro x t hx hφ u hu htu
  rcases hx.le.eq_or_lt with rfl|ht
  · rw [show u = s by exact le_antisymm hu.2 hu.1,hφ]
    exact le_of_tendsto_of_tendsto hy.norm ((f.jointP hr hs hy).norm.const_mul H)
      (Eventually.of_forall fun n => (hh n).now hn.1)
  obtain ⟨g,hg⟩ := hx
  choose y h0 hf using fun n => (g.bounds hn).exists_forward (S n) (Y n)
  have hi : Tendsto (fun n => segment (y n) (S n)) along (𝓝 (segment x s)) := by
    simp only [h0,hφ]
    exact hy
  have hb := (g.bounds hn).continue_at hs ht hf hg hi
  have hd := (((f.P r t).continuous.continuousAt.tendsto.comp hb).norm.const_mul H)
  rcases hu.1.eq_or_lt with rfl|hu'
  · apply le_of_tendsto_of_tendsto hi.norm hd
    filter_upwards [hs.eventually_lt_const ht,(hs.const_sub t).eventually_lt_const htu]
      with n hn' hn''
    exact hh n _ _ ⟨g,hf n _ hn'.le⟩ (h0 n) _ (left_mem_Icc.mpr hn'.le) hn''
  have hv := (g.bounds hn).continue_at hs hu' hf (hg.restrict le_rfl hu.1 hu.2) hi
  apply le_of_tendsto_of_tendsto hv.norm hd
  filter_upwards [hs.eventually_lt_const hu'] with n hn'
  exact hh n _ _ ⟨g,hf n _ (hn'.le.trans hu.2)⟩ (h0 n) _ ⟨hn'.le,hu.2⟩ htu

end Guard

end Floquet


end CyclicDelay
