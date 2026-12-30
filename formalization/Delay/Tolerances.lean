module

public import Delay.Recenter

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic

/-- Fix the wide threshold first, then the budget and the endpoint radius.
The same choices apply on the original time axis. -/
structure Tolerances {p : Parameters} (w : Design c p) where
  ρ : ℝ
  ν : ℝ
  θ : ℝ
  ε : ℝ
  l : ℝ
  wide : 0 < ρ
  budget : 0 < ν
  bridge : 0 < θ
  radius : 0 < ε
  length : 0 < l
  root : Real.sqrt ν ≤ ρ
  start : ρ ≤ θ
  perturb : ν ≤ θ
  endpt : ν ≤ ε
  restart : ∀ k ≤ w.P, w.Restarts k θ
  land : ∀ k ≤ w.P, w.Lands ρ k ε
  record : w.FromRecord l ν

variable {p : Parameters} {w : Design c p} {k : ℕ} {s t a : ℝ} {x : Curve c} {d : Trial c p}

namespace Tolerances

theorem choose (w : Design c p) {upper : ℝ} (hu : 0 < upper) :
    ∃ r : Tolerances w, r.ρ ≤ upper ∧ r.ν ≤ upper := by
  obtain ⟨θ,hθ,h⟩ := w.restart
  obtain ⟨l,hl,V,hV,hrec⟩ := w.record_entry
  let ρ := min θ upper
  have hρ : 0 < ρ := lt_min hθ hu
  obtain ⟨ε,he,hend⟩ := w.lands hρ
  let ν := min (min ρ V) (min ε (ρ^2))
  have hν : 0 < ν := by unfold ν; positivity
  have h₁ : ν ≤ ρ := le_trans (min_le_left _ _) (min_le_left _ _)
  have h₂ : ν ≤ V := le_trans (min_le_left _ _) (min_le_right _ _)
  have h₃ : ν ≤ ε := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₄ : ν ≤ ρ^2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h₅ := (Real.sqrt_le_iff).mpr ⟨hρ.le,h₄⟩
  exact ⟨⟨ρ,ν,θ,ε,l,hρ,hν,hθ,he,hl,h₅,min_le_left _ _,h₁.trans (min_le_left _ _),h₃,
    h,hend,fun d x hn => hrec d x (hn.trans h₂)⟩,min_le_right _ _,h₁.trans (min_le_right _ _)⟩

variable (r : Tolerances w)

theorem cost_le (hd : d.ν ≤ r.ν) : cost d ≤ r.ρ := (Real.sqrt_le_sqrt hd).trans r.root

theorem reset (hd : d.ν ≤ r.ν) (hk : k ≤ w.P) (hx : Forward d.run x s)
    (hh : w.Wide d.η r.ρ k s (segment x s)) (he : segment x s ≠ 0) :
    (∀ t ∈ Icc s (s+w.L), r.θ*‖segment x s‖ ≤ ‖segment x t‖) ∧ w.Returns d x k s := by
  obtain ⟨h₁,h₂⟩ := r.restart k hk (d.shift s) _ _ (hd.trans r.perturb) r.wide.le r.start
    (Trial.normal hx hh he)
  have hp := norm_pos_iff.mpr he
  constructor
  · intro t ht
    have hg := h₁ (t-s) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [segment_smul,segment_shift,sub_add_cancel,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),le_inv_mul_iff₀ hp,mul_comm] at hg
    exact hg
  · simpa only [zero_add] using h₂.unshift (inv_ne_zero hp.ne')

theorem terminal (hd : d.ν ≤ r.ν) (hk : k ≤ w.P) (hx : Forward d.run x s)
    (hh : w.Tight d.η (cost d) k s (segment x s)) (he : segment x s ≠ 0)
    (ht : t-s ∈ Icc w.waitEnd w.D) :
    Landing w d.η r.ρ d.ν r.ε k t (segment x t) := by
  have htest : w.Wide d.η (cost d) k s (segment x s) := w.tight_wide le_rfl hh
  have h₁ := r.land k hk (d.shift s) _ _ (hd.trans r.endpt) (Trial.normal hx htest he) ht
  rw [segment_smul,segment_shift,sub_add_cancel] at h₁
  have h₂ := Landing.unscale (inv_ne_zero (norm_pos_iff.mpr he).ne') h₁
  have hh' := Landing.unshift (η := d.η) (h := s) h₂
  rwa [sub_add_cancel] at hh'

theorem record_return (hd : d.ν ≤ r.ν) (hx : Forward d.run x (s-r.l))
    (hh : Record (p.rate+1) x s r.l) : w.Returns d x w.P (w.L₀+s) := by
  have hf : Forward d.run x (-r.l+s) := by rwa [neg_add_eq_sub]
  have hp := hh.1
  have hgo := Trial.translate s hf
  have h₁ := hh.translate.scale (inv_pos.mpr hp)
  have h₂ := r.record (d.shift s) _ hd
    (fun t ht => Trial.smul (hgo t ht) (inv_pos.mpr hp).le) h₁ (by
      rw [ContinuousMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      change ‖x s‖⁻¹*‖x (0+s)‖ = 1
      rw [zero_add,inv_mul_cancel₀ hp.ne'])
  exact h₂.unshift (inv_ne_zero hp.ne')

end Tolerances

end CyclicDelay
