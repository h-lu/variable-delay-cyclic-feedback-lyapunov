module

public import Delay.RatioDecay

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

/-- The same small tolerance works for each earlier point and the projected endpoint. -/
theorem relative_accuracy (hr : 0 < r) (hB : 0 < B) (hk : 0 ≤ K) (D : ℝ) (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ν ∈ Icc 0 δ, ∀ x s t, f.Run ν x s t → t-s ≤ D →
      ‖segment x s‖ ≤ B*‖f.P r s (segment x s)‖ → Relaxed (segment x s) K δ →
      (∀ u ∈ Icc s t, ‖segment x u - f.U u s (segment x s)‖ ≤ ε*‖f.P r t (segment x t)‖) ∧
      ‖f.P r t (segment x t) - f.P r t (f.U t s (segment x s))‖ ≤ ε*‖f.P r t (segment x t)‖ := by
  obtain ⟨C,hC,hc⟩ := f.proj_bound hr
  obtain ⟨A,hA,ha⟩ := f.bounded_inverse hr D
  let d := (ε/(1+ε))/(C*B*A)
  have hp := one_pos.trans_le hC
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,hh⟩ := f.accuracy hk D hd
  refine ⟨δ,hδ,fun ν hn x s t hx ht hy hl => ?_⟩
  let X := segment x s
  let Y := f.P r t (f.U t s X)
  let Z := f.P r t (segment x t)
  have h₁ (u : ℝ) (hu : u ∈ Icc s t) : ‖segment x u - f.U u s X‖ ≤ d*‖X‖ :=
    hh _ hn _ _ _ _ (hx.restrict le_rfl hu.1 hu.2) ((sub_le_sub hu.2 le_rfl).trans ht)
      (regularAt.of_relaxed hl)
  have h₂ : ‖Z-Y‖ ≤ C*(d*‖X‖) := by
    unfold Z Y
    rw [← map_sub]
    exact (hc _ _).trans (mul_le_mul_of_nonneg_left (h₁ _ (right_mem_Icc.mpr hx.le)) hp.le)
  have h₃ : ‖X‖ ≤ B*(A*‖Y‖) := by
    unfold Y
    rw [f.transport hr hx.le]
    exact hy.trans (mul_le_mul_of_nonneg_left (ha _ _ hx.le ht _ (f.idem hr s X)) hB.le)
  have h₄ : C*(d*‖X‖) ≤ ε*‖Z‖ := by
    have hi : C*(d*‖X‖) ≤ ε/(1+ε)*‖Y‖ := by
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hd.le) hp.le).trans
      unfold d
      exact le_of_eq (by field_simp)
    have hb : (1+ε)*(C*(d*‖X‖)) ≤ ε*‖Y‖ := by
      rw [div_mul_eq_mul_div ε (1+ε),le_div_iff₀' (by positivity : 0 < 1+ε)] at hi
      exact hi
    have hz := norm_le_norm_sub_add Y Z
    rw [norm_sub_rev] at hz
    linarith [mul_le_mul_of_nonneg_left (hz.trans (add_le_add h₂ le_rfl)) hε.le]
  exact ⟨fun u hu => (h₁ u hu).trans
    ((le_mul_of_one_le_left (by positivity) hC).trans h₄),h₂.trans h₄⟩

theorem exact_short (hr : 0 < r) (hB : 0 < B) :
    ∃ H : ℝ, B ≤ H ∧ ∀ s u t, s ≤ u → u ≤ t → t-u < 2*c.r →
      ∀ x, ‖x‖ ≤ B*‖f.P r s x‖ → ‖f.U u s x‖ ≤ H*‖f.P r t (f.U t s x)‖ := by
  obtain ⟨C,hC,h⟩ := f.exact_ratio hr hB
  obtain ⟨A,_,ha⟩ := f.bounded_inverse hr (2*c.r)
  refine ⟨max B (C*A),le_max_left _ _,fun s u t su ut ht x hx => ?_⟩
  have hi := ha _ _ ut ht.le _ (f.idem hr u (f.U u s x))
  rw [← f.transport hr ut,f.rep.compose su ut] at hi
  apply (h _ _ su _ hx).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (zero_le_one.trans hC)

theorem short (hr : 0 < r) (hB : 0 < B) :
    ∃ H : ℝ, B ≤ H ∧ ∀ K ≥ (0:ℝ), ∀ D : ℝ, ∃ δ ∈ Ioc (0 : ℝ) 1,
      ∀ ν ∈ Icc 0 δ, ∀ x s t, f.Run ν x s t → t-s ≤ D →
      ‖segment x s‖ ≤ B*‖f.P r s (segment x s)‖ → Relaxed (segment x s) K δ →
        ∀ u ∈ Icc s t, t-u < 2*c.r →
        ‖segment x u‖ ≤ H*‖f.P r t (segment x t)‖ := by
  obtain ⟨C,hC,h⟩ := f.exact_short hr hB
  have hp := hB.trans_le hC
  refine ⟨1+2*C,by linarith,fun K hK D => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := f.relative_accuracy hr hB hK D one_pos
  refine ⟨δ,hδ,fun ν hn x s t hx ht hs hl u hu htu => ?_⟩
  obtain ⟨he,hp'⟩ := hh ν hn x s t hx ht hs hl
  have hz := norm_le_norm_sub_add (f.P r t (f.U t s (segment x s))) (f.P r t (segment x t))
  rw [norm_sub_rev] at hz
  have hw : ‖f.P r t (f.U t s (segment x s))‖ ≤ 2*‖f.P r t (segment x t)‖ :=
    by linarith
  apply (norm_le_norm_sub_add _ (f.U u s (segment x s))).trans
  apply (add_le_add (he _ hu) ((h _ _ _ hu.1 hu.2 htu _ hs).trans
    (mul_le_mul_of_nonneg_left hw hp.le))).trans
  exact le_of_eq (by ring)

end Floquet


end CyclicDelay
