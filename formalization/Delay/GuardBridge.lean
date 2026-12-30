module

public import Delay.ProjectionError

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

def Near (r ε t : ℝ) (φ : History c) :=
  ‖φ-f.P r t φ‖ ≤ ε*‖f.P r t φ‖

theorem Near.bound {f : Floquet c} (h : f.Near r ε t φ) (he : ε ≤ 1) :
    ‖φ‖ ≤ 2*‖f.P r t φ‖ :=
  (norm_le_norm_sub_add _ _).trans (by
    rw [two_mul]
    exact add_le_add (h.trans (mul_le_of_le_one_left (norm_nonneg _) he)) le_rfl)

theorem near_long (hr : 0 < r) (hB : 0 < B) (hk : 0 ≤ K) (he : ε ∈ Ioc 0 1) :
    ∀ᶠ n : ℕ in atTop, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ν ∈ Icc 0 δ, ∀ x s t, f.Run ν x s t →
      t = s+n*f.T → ‖segment x s‖ ≤ B*‖f.P r s (segment x s)‖ →
      Relaxed (segment x s) K δ → f.Near r ε t (segment x t) := by
  have hp : 0 < ε/4 := by linarith [he.1]
  filter_upwards [f.close_n hr hB hp] with n hn
  obtain ⟨δ,hδ,h⟩ := f.relative_accuracy hr hB hk (n*f.T) hp
  refine ⟨δ,hδ,fun ν hν x s t hx ht hi hl => ?_⟩
  obtain ⟨hu,hv⟩ := h _ hν _ _ _ hx (by linarith) hi hl
  let y := f.U t s (segment x s)
  let z := segment x t
  let Y := f.P r t y
  let Z := f.P r t z
  have h₁ : ‖z-y‖ ≤ ε/4*‖Z‖ := hu _ (right_mem_Icc.mpr hx.le)
  have h₂ : ‖Y-Z‖ ≤ ε/4*‖Z‖ := by rw [norm_sub_rev]; exact hv
  have h₃ : ‖y-Y‖ ≤ ε/4*‖Y‖ := by
    dsimp only [Y,y]
    rw [ht]
    exact hn _ _ hi
  have h₄ : ‖Y‖ ≤ 2*‖Z‖ := (norm_le_norm_sub_add Y Z).trans (by
    rw [two_mul]
    exact add_le_add (h₂.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [he.2]))) le_rfl)
  exact (norm_sub_le_norm_sub_add_norm_sub z y Z).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub y Y Z).trans
      (add_le_add (h₃.trans (mul_le_mul_of_nonneg_left h₄ hp.le)) h₂))).trans_eq (by
        change _ = ε * ‖Z‖
        ring))

def Bridge (r B H K δ D : ℝ) :=
  ∀ ν ∈ Icc 0 δ, ∀ x s t, f.Run ν x s t → t-s ≤ D →
    ‖segment x s‖ ≤ B*‖f.P r s (segment x s)‖ → Relaxed (segment x s) K δ →
    ∀ u ∈ Icc s t, t-u < 2*c.r →
      ‖segment x u‖ ≤ H*‖f.P r t (segment x t)‖

theorem Relax (h : Relaxed φ K a) (hd : a ≤ b) : Relaxed φ K b :=
  fun θ ψ => (h θ ψ).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd) (norm_nonneg _))

theorem Bridge.weaken {f : Floquet c} (h : f.Bridge r B H K δ D) (ha : a ≤ δ)
    (hb : H ≤ b) : f.Bridge r B b K a D := by
  intro ν hn x s t hx ht hi hl u hu he
  exact (h _ ⟨hn.1,hn.2.trans ha⟩ _ _ _ hx ht hi (Relax hl ha) _ hu he).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem regular_end (hx : f.Run ν x s t) (hn : ν ∈ Icc 0 1) (ht : s+c.r ≤ t)
    (h : ∀ u ∈ Icc (t-c.r) t, ‖segment x u‖ ≤ R) (he : 0 ≤ δ) :
    ∀ θ ψ : Window c, ‖segment x t θ - segment x t ψ‖ ≤ f.J*R*|θ.val-ψ.val| + δ := by
  have ht' : t-c.r ≤ t := sub_le_self _ c.hr.le
  have hm (θ : Window c) : t+θ.val ∈ Icc (t-c.r) t :=
    ⟨by linarith [θ.property.1],add_le_of_nonpos_right θ.property.2⟩
  intro θ ψ
  apply le_trans _ (le_add_of_nonneg_right he)
  change ‖x (t+θ.val)-x (t+ψ.val)‖ ≤ _
  simpa only [add_sub_add_left_eq_sub] using (hx.choose.bounds hn).increment
    (hx.choose_spec.restrict (by linarith : s ≤ t-c.r) ht' le_rfl) h (hm θ) (hm ψ)

theorem regular_bound (hx : f.Run ν x s t) (hn : ν ∈ Icc 0 1) (ht : s+c.r ≤ t)
    (hH : 0 ≤ H) (hp : ‖f.P r t (segment x t)‖ ≤ L*‖segment x t‖)
    (h : ∀ u ∈ Icc s t, t-u < 2*c.r → ‖segment x u‖ ≤ H*‖f.P r t (segment x t)‖) :
    Relaxed (segment x t) (f.J*(H*L)) 0 := by
  have hi (u : ℝ) (hu : u ∈ Icc (t-c.r) t) :
      ‖segment x u‖ ≤ H*(L*‖segment x t‖) :=
    (h u ⟨by linarith [hu.1],hu.2⟩ (by linarith [hu.1,c.hr])).trans
      (mul_le_mul_of_nonneg_left hp hH)
  intro θ ψ
  apply (f.regular_end hx hn ht hi (le_refl 0) θ ψ).trans
  exact le_of_eq (by ring)

end Floquet


end CyclicDelay
