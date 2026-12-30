module

public import Delay.Blend

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Splice

variable {a b B D K s t T p u ε : ℝ} {x y z : Curve c} {F : Law c}


def cost (c : Cycle) (K : ℝ) := c.r⁻¹+K+K

theorem cost_pos (c : Cycle) (hk : 0 < K) : 0 < cost c K :=
  add_pos (add_pos (inv_pos.mpr c.hr) hk) hk

theorem bound_error (h : LawBounds F K) (hx : Solves F x a u) (hz : Solves F z a u)
    (b : ℝ) (i : Row c) :
    ∀ᵐ t, t ∈ Ioo a u → residual F (blend x z b) i t = 0 ∨ b ≤ t ∧
      |residual F (blend x z b) i t| ≤ cost c K*‖segment z t - segment x t‖ := by
  have hc : AbsolutelyContinuousOnInterval (ramp c b) a u :=
    (ramp_lip _ _).lipschitzOnWith.absolutelyContinuousOnInterval
  filter_upwards [(hx.rateEq i).rate,(hz.rateEq i).rate,hc.ae_differentiableAt,h.lip i]
    with t ht ht' hd hl
  intro hs
  rcases lt_or_ge t b with hb|hb
  · left
    have he : (fun v => blend x z b v i) =ᶠ[𝓝 t] fun v => x v i := by
      filter_upwards [Iio_mem_nhds hb] with v hv
      rw [before x z (le_of_lt hv)]
    rw [residual,he.deriv_eq,(ht hs).deriv,before_seg x z hb.le,sub_self]
  right
  refine ⟨hb,?_⟩
  have hder := (ht hs).add ((hd (by rw [uIcc_of_le hx.1]; exact Ioo_subset_Icc_self hs)).hasDerivAt.mul
    ((ht' hs).sub (ht hs)))
  let R := ‖segment z t - segment x t‖
  have h₁ : |deriv (ramp c b) t * (z t i - x t i)| ≤ c.r⁻¹*R := by
    rw [abs_mul]
    apply mul_le_mul (show |deriv (ramp c b) t| ≤ c.r⁻¹ from
      norm_deriv_le_of_lipschitz (ramp_lip c b)) _ (abs_nonneg _) (inv_nonneg.mpr c.hr.le)
    have hh := norm_coord_le (segment (z-x) t) (origin c) i
    rw [segment_at,segment_sub] at hh
    exact hh
  have h₂ : |ramp c b t * (F t (segment z t) i - F t (segment x t) i)| ≤ K * R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ramp_bound _ _ _)).trans (hl _ _)
  have h₃ : |F t (segment x t) i - F t (segment (blend x z b) t) i| ≤ K * R := by
    rw [abs_sub_comm]
    exact (hl _ _).trans (mul_le_mul_of_nonneg_left (blend_close x z b t) h.pos.le)
  have he : deriv (fun v => blend x z b v i) t = _ := hder.deriv
  rw [residual,he,show ∀ (l m n o : ℝ), l+(m+n)-o = m+n+(l-o) by intros;ring,
    cost,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

theorem approximate_blend (h : LawBounds F K)
    (hx : Solves F x a (b+2*c.r)) (hz : Solves F z a (b+2*c.r)) (hd : 0 < D)
    (hB : ∀ t ∈ Icc b (b+2*c.r), D < ‖segment x t‖ - ‖segment z t - segment x t‖ ∧
      cost c K * ‖segment z t - segment x t‖ ≤ ε * D) :
    Approximate F (blend x z b) a (b+2*c.r) ε := by
  refine ⟨blend_ac hx hz b,b,b+2*c.r,D,hd,fun t ht => ?_,fun i => ?_⟩
  · have hh := norm_sub_norm_le (segment x t) (segment (blend x z b) t)
    rw [norm_sub_rev] at hh
    exact (hB t ht).1.trans_le (by linarith [hh.trans (blend_close x z b t)])
  filter_upwards [bound_error h hx hz b i] with t ht
  intro hu
  exact (ht hu).imp_right fun ⟨hl,hr⟩ => ⟨⟨hl,hu.2.le⟩,hr.trans (hB _ ⟨hl,hu.2.le⟩).2⟩

end Splice

end CyclicDelay
