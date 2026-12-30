module

public import Delay.Laws
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

/-- The weight is flat on the incoming history. -/
def growthWeight (K s t : ℝ) : ℝ := Real.exp (2 * K * (max s t - s))

variable {F : Law c} {K s t C : ℝ} {x y : Curve c}

theorem weight_pos (K s t : ℝ) : 0 < growthWeight K s t := Real.exp_pos _

theorem weight_le (hK : 0 < K) (s : ℝ) : Monotone (growthWeight K s) := by
  intro u v huv
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub (max_le_max le_rfl huv) le_rfl) (by positivity)


theorem weight_one (hK : 0 < K) (s t : ℝ) : 1 ≤ growthWeight K s t :=
  Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_left _ _)))

theorem continuous_weight (K s : ℝ) : Continuous (growthWeight K s) :=
  ((continuous_const.mul ((continuous_const.max continuous_id).sub continuous_const))).rexp

theorem integral_weight_bound {f : ℝ → ℝ} (hst : s ≤ t) (hc : 0 ≤ C)
    (h : ∀ᵐ u, u ∈ Ioc s t → ‖f u‖ ≤ K * (growthWeight K s u * C)) :
    ‖∫ u in s..t, f u‖ ≤ growthWeight K s t * (C / 2) := by
  let g := fun u => K * (Real.exp (2*K*(u-s)) * C)
  have hi : IntervalIntegrable g volume s t :=
    (continuous_const.mul
      (Continuous.mul (Continuous.rexp
        (continuous_const.mul (continuous_id.sub continuous_const))) continuous_const)
        : Continuous g).intervalIntegrable _ _
  have hd (u : ℝ) (_ : u ∈ uIcc s t) :
      HasDerivAt (fun v => Real.exp (2*K*(v-s)) * (C / 2)) (g u) u := by
    have he := (((hasDerivAt_id' u).sub_const s).const_mul (2*K)).exp.mul_const (C/2)
    convert he using 1
    unfold g
    ring
  calc
    _ ≤ ∫ u in s..t, g u := by
      apply intervalIntegral.norm_integral_le_of_norm_le hst _ hi
      filter_upwards [h] with u hu
      intro hu'
      simpa only [g, growthWeight, max_eq_right hu'.1.le] using hu hu'
    _ ≤ _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, growthWeight, max_eq_right hst]
      exact sub_le_self _ (by positivity)

/-- Rowwise estimate for two paths with a common law. -/
theorem LawBounds.integral_diff (h : LawBounds F K) (hst : s ≤ t) (hc : 0 ≤ C)
    (hxy : ∀ u ∈ Icc s t, ‖segment x u - segment y u‖ ≤ growthWeight K s u * C) (i : Row c) :
    ‖(∫ u in s..t, F u (segment x u) i) - (∫ u in s..t, F u (segment y u) i)‖ ≤
      growthWeight K s t * (C / 2) := by
  rw [← intervalIntegral.integral_sub (h.integrable x i s t) (h.integrable y i s t)]
  apply integral_weight_bound hst hc
  filter_upwards [h.lip i] with u hu
  intro hst'
  exact (hu _ _).trans (mul_le_mul_of_nonneg_left (hxy u (Ioc_subset_Icc_self hst')) h.pos.le)

/-- A weighted supremum estimate on a finite interval. It includes the lagging
part of the terminal history, which can still be part of the initial history. -/
theorem LawBounds.segment_diff (h : LawBounds F K) (hx : Solves F x s t)
    (hy : Solves F y s t) :
    ‖segment x t - segment y t‖ ≤
      growthWeight K s t * (2 * ‖segment x s - segment y s‖) := by
  let A := ‖segment x s - segment y s‖
  let g := fun u => (growthWeight K s u)⁻¹ * ‖segment x u - segment y u‖
  have hc : Continuous g :=
    ((continuous_weight K s).inv₀ (fun u => (weight_pos _ _ _).ne')).mul
      ((continuous_segment x).sub (continuous_segment y)).norm
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.1) hc.continuousOn
  let C := g v
  have hC : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (weight_pos _ _ _).le) (norm_nonneg _)
  have hm (u : ℝ) (hu : u ∈ Icc s t) :
      ‖segment x u - segment y u‖ ≤ growthWeight K s u * C :=
    (inv_mul_le_iff₀ (weight_pos K s u)).mp (hmax hu)
  have hA : 0 ≤ A := norm_nonneg _
  have hv' : ‖segment x v - segment y v‖ ≤ A + growthWeight K s v * (C / 2) := by
    have hpos := mul_nonneg (weight_pos K s v).le (div_nonneg hC (by norm_num : (0:ℝ) ≤ 2))
    apply (ContinuousMap.norm_le _ (add_nonneg hA hpos)).mpr
    intro θ
    let u := v + θ.val
    change ‖x u - y u‖ ≤ _
    have huv : u ≤ v := add_le_of_nonpos_right θ.property.2
    rcases le_total u s with hus | hsu
    · let ζ : Window c := ⟨u - s, by
        constructor
        · dsimp [u]
          linarith [hv.1, θ.property.1]
        · exact sub_nonpos.mpr hus⟩
      have hζ : (segment x s - segment y s) ζ = x u - y u := by
        change x (s + (u - s)) - y (s + (u - s)) = _
        rw [add_sub_cancel]
      rw [← hζ]
      exact ((segment x s - segment y s).norm_coe_le_norm ζ).trans (le_add_of_nonneg_right hpos)
    · have hut := huv.trans hv.2
      apply (pi_norm_le_iff_of_nonneg (add_nonneg hA hpos)).mpr
      intro i
      rw [Pi.sub_apply, hx.integral_at ⟨hsu,hut⟩, hy.integral_at ⟨hsu,hut⟩, add_sub_add_comm]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact (norm_le_pi_norm (x s - y s) i).trans (norm_now_le (x-y) s)
      · exact (h.integral_diff (x := x) (y := y) hsu hC
          (fun z hz => hm _ ⟨hz.1,hz.2.trans hut⟩) i).trans
          (mul_le_mul_of_nonneg_right (weight_le h.pos s huv) (by positivity))
  have hbound : C ≤ 2 * A := by
    have he : growthWeight K s v * C = ‖segment x v - segment y v‖ :=
      mul_inv_cancel_left₀ (weight_pos _ _ _).ne' _
    have ha := mul_le_mul_of_nonneg_right (weight_one h.pos s v) hA
    apply le_of_mul_le_mul_left _ (weight_pos K s v)
    linarith
  exact (hm t ⟨hx.1, le_rfl⟩).trans
    (mul_le_mul_of_nonneg_left hbound (weight_pos _ _ _).le)

theorem LawBounds.unique (h : LawBounds F K) (hx : Solves F x s t)
    (hy : Solves F y s t) (hxy : segment x s = segment y s) :
    segment x t = segment y t := by
  have h' := h.segment_diff hx hy
  rw [hxy, sub_self, norm_zero, mul_zero, mul_zero] at h'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h')

end CyclicDelay
