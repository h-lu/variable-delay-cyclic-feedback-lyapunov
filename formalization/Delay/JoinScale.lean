module

public import Delay.BlendErrors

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

open Splice

theorem join_scale {v : History c} (hv : v ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, f.P 1 b v = v → ∀ x z : Curve c,
      Entire (Solves (rhs f.q f.η)) x → Entire (Solves (rhs f.q f.η)) z →
      ‖segment x b-v‖ < δ → ‖segment z b-segment x b‖ < δ → ∀ a, a ≤ b →
      Approximate (rhs f.q f.η) (blend x z b) a (b+2*c.r) ε := by
  obtain ⟨C,hC,hl⟩ := f.bounded_inverse one_pos (2*c.r)
  let D := ‖v‖/C/3
  let W := f.W (2*c.r)
  have hW : 0 < W := f.Wpos _
  have hD : 0 < D := div_pos (div_pos (norm_pos_iff.mpr hv) hC) (by norm_num)
  have hc := cost_pos c f.laws.pos
  refine ⟨min (D/W) (ε*D/(cost c f.K*W)),lt_min (div_pos hD hW)
    (div_pos (mul_pos he hD) (mul_pos hc hW)),fun b hb x z hx hz hx' hz' a ha => ?_⟩
  have hu : a ≤ b + 2*c.r := ha.trans (le_add_of_nonneg_right (by linarith [c.hr]))
  refine approximate_blend f.laws (hx _ _ hu) (hz _ _ hu) hD (fun t ht => ?_)
  have ht' : t-b ≤ 2*c.r := by linarith [ht.2]
  have hp : 3*D ≤ ‖f.U t b v‖ := by
    have h := (div_le_iff₀' hC).mpr (hl _ _ ht.1 ht' v hb)
    unfold D
    linarith
  have hh : ‖segment x t - f.U t b v‖ ≤ W * ‖segment x b - v‖ := by
    rw [← f.rep.2 _ _ _ (hx b t ht.1),← map_sub]
    exact f.bound ht.1 ht' _
  have hh' : ‖segment z t-segment x t‖ ≤ W * ‖segment z b-segment x b‖ := by
    rw [← f.rep.2 _ _ _ (hx b t ht.1),← f.rep.2 _ _ _ (hz b t ht.1),← map_sub]
    exact f.bound ht.1 ht' _
  constructor
  · have h₁ := hh.trans_lt ((lt_div_iff₀' hW).mp (lt_min_iff.mp hx').1)
    have h₂ := hh'.trans_lt ((lt_div_iff₀' hW).mp (lt_min_iff.mp hz').1)
    have h₃ := norm_sub_norm_le (f.U t b v) (segment x t)
    rw [norm_sub_rev] at h₃
    linarith
  apply (mul_le_mul_of_nonneg_left hh' hc.le).trans
  rw [← mul_assoc]
  exact ((lt_div_iff₀' (mul_pos hc hW)).mp (lt_min_iff.mp hz').2).le

end Floquet

end CyclicDelay
