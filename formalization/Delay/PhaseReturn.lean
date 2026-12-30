module

public import Delay.OrdinaryIndex

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Sp

open Asymptotic
variable {S : Type} [Fintype S]

/-- Simultaneous return of any finite family on the complex unit circle. -/
theorem simultaneous {z : S → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ∃ N : ℕ → ℕ, Tendsto N along atTop ∧
      ∀ i, Tendsto (fun n => (z i)^(N n)) along (𝓝 1) := by
  let f (n : ℕ) (i : S) := z i ^ n
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp [f,norm_pow,hz]
  obtain ⟨v,hv⟩ := bounded_limit (Eventually.of_forall hf)
  have he (n : ℕ) : ∃ m : ℕ, n+n ≤ m ∧ dist (f m) v < small n :=
    (((eventually_ge_atTop (n+n)).filter_mono along_le).and
      (hv.eventually (Metric.ball_mem_nhds v (small_pos n)))).exists
  choose m hm using he
  have hu : Tendsto (fun n => f (m n)) along (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hm n).2.le) small_zero
  refine ⟨fun n => m n-n,tendsto_atTop_mono' along ?_ (tendsto_id.mono_left along_le),fun i => ?_⟩
  · filter_upwards with n
    exact Nat.le_sub_of_add_le (hm n).1
  have hw : ‖v i‖ = 1 := tendsto_nhds_unique (tendsto_pi_nhds.mp hv i).norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by simp [f,norm_pow,hz]))
  have hne : v i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hl := (tendsto_pi_nhds.mp hu i).div (tendsto_pi_nhds.mp hv i) hne
  rw [div_self hne] at hl
  apply hl.congr'
  filter_upwards with n
  have hn : n ≤ m n := (Nat.le_add_right _ _).trans (hm n).1
  have hi : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  unfold f
  rw [pow_sub₀ _ hi hn,Pi.div_apply,div_eq_mul_inv]

variable {t : ℕ → ℂ}

theorem bin_lim (ht : Tendsto (fun n => ‖t n‖) along atTop) (k : ℕ) :
    Tendsto (fun n => (bin k).eval (t n) / t n ^ k) along
      (𝓝 (k.factorial:ℂ)⁻¹) := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    have h := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp ht))
    have hh := (ih.mul ((h.const_mul (k:ℂ)).const_sub 1)).div_const ((k:ℂ)+1)
    rw [mul_zero,sub_zero,mul_one] at hh
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_inv_rev,← div_eq_mul_inv]
    apply hh.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have ht' := norm_pos_iff.mp hn
    rw [bin_succ,pow_succ]
    dsimp
    field_simp

theorem bin_lower (ht : Tendsto (fun n => ‖t n‖) along atTop) {k d : ℕ} (hk : k < d) :
    Tendsto (fun n => (bin k).eval (t n) / t n ^ d) along (𝓝 0) := by
  have h := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp ht))
  have hh := (bin_lim ht k).mul (h.pow (d-k))
  rw [zero_pow (Nat.sub_pos_of_lt hk).ne',mul_zero] at hh
  apply hh.congr'
  filter_upwards with n
  dsimp only [Function.comp_apply]
  rw [inv_pow,div_eq_mul_inv,div_eq_mul_inv,mul_assoc,← mul_inv,← pow_add,
    Nat.add_sub_of_le hk.le]

end Sp


end CyclicDelay
