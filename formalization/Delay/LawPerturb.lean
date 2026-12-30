module

public import Delay.PeriodRates

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {F G : Law c} {K L s t d : ℝ} {x y : Curve c}

/-- Evolution with a uniformly bounded residual. The incoming histories agree.
The bound on the residual only concerns the actual histories in this comparison. -/
theorem LawBounds.residual (h : LawBounds F K) (g : LawBounds G L)
    (hx : Solves F x s t) (hy : Solves G y s t) (he : segment x s = segment y s)
    (hd : 0 ≤ d) (hr : ∀ i, ∀ᵐ u, u ∈ Icc s t →
      ‖G u (segment y u) i - F u (segment y u) i‖ ≤ K*d) :
    ‖segment x t - segment y t‖ ≤ growthWeight K s t * d := by
  let w (v : ℝ) := (growthWeight K s v)⁻¹ * ‖segment x v-segment y v‖
  have hc : Continuous w :=
    ((continuous_weight K s).inv₀ (fun u => (weight_pos _ _ _).ne')).mul
      ((continuous_segment x).sub (continuous_segment y)).norm
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.1) hc.continuousOn
  let C := w v
  have hC : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (weight_pos _ _ _).le) (norm_nonneg _)
  have hb (u : ℝ) (hu : u ∈ Icc s t) :
      ‖segment x u-segment y u‖ ≤ growthWeight K s u*C :=
    (inv_mul_le_iff₀ (weight_pos K s u)).mp (hm hu)
  have hu (u : ℝ) (hu : u ∈ Icc s v) (i : Row c) :
      ‖x u i-y u i‖ ≤ growthWeight K s u*((C+d)/2) := by
    have hut := hu.2.trans hv.2
    have hi : x s = y s := by rw [← segment_at x,he,segment_at]
    rw [hx.integral_at ⟨hu.1,hut⟩,hy.integral_at ⟨hu.1,hut⟩,hi,add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (h.integrable x i s u) (g.integrable y i s u)]
    apply integral_weight_bound hu.1 (add_nonneg hC hd)
    filter_upwards [h.lip i,hr i] with a ha he'
    intro ha'
    have ht' : a ∈ Icc s t := ⟨ha'.1.le,ha'.2.trans hut⟩
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F a (segment y a) i) _).trans
    rw [mul_add,mul_add,norm_sub_rev (F a (segment y a) i)]
    apply add_le_add ((ha _ _).trans (mul_le_mul_of_nonneg_left (hb a ht') h.pos.le))
    exact (he' ht').trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hd (weight_one h.pos _ _)) h.pos.le)
  have hh : ‖segment x v-segment y v‖ ≤ growthWeight K s v*((C+d)/2) := by
    have hp := (weight_pos K s v).le
    have hn : 0 ≤ growthWeight K s v*((C+d)/2) := by positivity
    apply (ContinuousMap.norm_le _ hn).mpr
    intro θ
    let u := v+θ.val
    have huv : u ≤ v := add_le_of_nonpos_right θ.property.2
    change ‖x u-y u‖ ≤ _
    rcases le_total u s with hs|hs
    · let ζ : Window c := ⟨u-s,by
        constructor
        · unfold u; linarith [hv.1,θ.property.1]
        · exact sub_nonpos.mpr hs⟩
      have hz : x u = y u := by
        have hh := DFunLike.congr_fun he ζ
        change x (s+(u-s)) = y (s+(u-s)) at hh
        rwa [add_sub_cancel] at hh
      rwa [hz,sub_self,norm_zero]
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro i
    exact (hu u ⟨hs,huv⟩ i).trans (mul_le_mul_of_nonneg_right
      (weight_le h.pos s huv) (by positivity))
  have hv' : C ≤ (C+d)/2 := (inv_mul_le_iff₀ (weight_pos K s v)).mpr hh
  exact (hb t ⟨hx.1,le_rfl⟩).trans (mul_le_mul_of_nonneg_left
    (by linarith : C ≤ d) (weight_pos _ _ _).le)


end CyclicDelay
