module

public import Delay.StrictTube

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
variable {δ ε B D : ℝ} {n j : ℕ} {x : Curve c}


theorem enter (h : f.Stationary) (hr : 0 < r) (hb : 0 < B) (hd : 0 < δ) :
    ∃ m : ℕ, ∀ φ, ‖φ‖ ≤ B*‖f.cutAt r φ‖ → f.Tube r δ (f.stage m φ) := by
  obtain ⟨m,hm⟩ := f.close_late h hr hb hd
  refine ⟨m,fun φ hx t ht => ?_⟩
  rw [stage,h.add (f.stage_pos m) ht]
  apply (hm _ (le_add_of_nonneg_right ht) _ hx).trans
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd.le
    (le_add_of_nonneg_right (Real.exp_pos _).le)) (norm_nonneg _)

namespace Tube

variable {f}

theorem strong (hs : f.Stationary) (hr : 0 < r) (hd : 0 < δ) (h : f.Tube r δ φ)
    (hn : f.evalTime f.T φ ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    ‖f.evalTime u (f.evalTime f.T φ) - f.cutAt r (f.evalTime u (f.evalTime f.T φ))‖ <
      δ*(1+Real.exp (-u))*‖f.cutAt r (f.evalTime u (f.evalTime f.T φ))‖ := by
  have hh : f.cutAt r φ ≠ 0 := by
    intro he
    have hb := h.bound
    rw [he,norm_zero,mul_zero] at hb
    exact hn (by rw [norm_le_zero_iff.mp hb,map_zero])
  rw [hs.add f.Tpos.le hu]
  apply (h _ (add_nonneg f.Tpos.le hu)).trans_lt
  apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr (hs.nz hr (add_nonneg f.Tpos.le hu) hh))
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (Real.exp_lt_exp.mpr (neg_lt_neg (lt_add_of_pos_left u f.Tpos))) _) hd

theorem interior (hs : f.Stationary) (hr : 0 < r) (hd : 0 < δ) (h : f.Tube r δ φ)
    (hn : f.evalTime f.T φ ≠ 0) : ∀ᶠ ψ in 𝓝 (f.evalTime f.T φ), f.Tube r δ ψ := by
  let y := f.evalTime f.T φ
  let B := 2*δ+1+1
  have hb : 0 < B := by unfold B; positivity
  have hy : ‖y‖ < B*‖f.cutAt r y‖ := by
    have hh : ‖y‖ ≤ (2*δ+1)*‖f.cutAt r y‖ := (h.shift hs hd f.Tpos.le).bound
    have hne : f.cutAt r y ≠ 0 := by
      intro he
      rw [he,norm_zero,mul_zero] at hh
      exact hn (norm_le_zero_iff.mp hh)
    exact hh.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (norm_pos_iff.mpr hne))
  obtain ⟨m,hm⟩ := f.close_late hs hr hb hd
  apply neighborhood
  intro x hx
  have hh := hx.norm.eventually_lt
    (((f.cutAt r).continuous.continuousAt.tendsto.comp hx).norm.const_mul B) hy
  have hu : ∀ᶠ n in along, ∀ u ∈ Icc 0 (m*f.T),
      ‖f.evalTime u (x n) - f.cutAt r (f.evalTime u (x n))‖ <
        δ*(1+Real.exp (-u))*‖f.cutAt r (f.evalTime u (x n))‖ := by
    apply compact_all isCompact_Icc
    intro u hu t ht he
    have hv := f.joint (s := 0) tendsto_const_nhds ht hx (he.mono fun _ hi => hi.1)
    have hz := (f.cutAt r).continuous.continuousAt.tendsto.comp hv
    exact (hv.sub hz).norm.eventually_lt (((ht.neg.rexp.const_add 1).const_mul δ).mul hz.norm)
      (h.strong hs hr hd hn hu.1)
  filter_upwards [hh,hu] with n hn hu'
  intro t ht
  rcases le_total t (m*f.T) with he|he
  · exact (hu' _ ⟨ht,he⟩).le
  exact (hm _ he _ hn.le).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd.le
    (le_add_of_nonneg_right (Real.exp_pos _).le)) (norm_nonneg _))

theorem gain (f : Floquet c) (hr : 0 < r) (hd : 0 < δ) :
    ∃ g : ℝ, 0 < g ∧ ∀ x, f.Tube r δ x → g * ‖x‖ ≤ ‖f.evalTime f.T x‖ := by
  obtain ⟨C,hC,hc⟩ := f.bounded_inverse hr f.T
  obtain ⟨L,hL,hl⟩ := f.proj_bound hr
  have hh : 0 < (2*δ+1)*(C*L) := by positivity
  refine ⟨_,inv_pos.mpr hh,fun x hx => ?_⟩
  have hi := hc _ _ f.Tpos.le (by simp : f.T-0 ≤ f.T) _ (f.idem hr 0 x)
  rw [← f.transport hr f.Tpos.le] at hi
  rw [inv_mul_le_iff₀ hh,mul_assoc,mul_assoc]
  exact hx.bound.trans (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_left (hl _ _) hC.le)) (by positivity))

end Tube
end Floquet

end CyclicDelay
