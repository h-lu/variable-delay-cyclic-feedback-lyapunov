module

public import Delay.Concatenate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic
variable {F : Law c} {K s t : ℝ} {S T : ℕ → ℝ} {x : ℕ → Curve c} {φ : History c}

/-- At a vanishing elapsed time the old part of the window is evaluated
in the converging initial history. The new part has uniformly small increment. -/
theorem moving_start {G : ℕ → Law c} (h : ∀ n, LawBounds (G n) K)
    (hs : Tendsto S along (𝓝 s)) (ht : Tendsto T along (𝓝 s))
    (hx : ∀ᶠ n in along, Solves (G n) (x n) (S n) (T n))
    (hi : Tendsto (fun n => segment (x n) (S n)) along (𝓝 φ)) :
    Tendsto (fun n => segment (x n) (T n)) along (𝓝 φ) := by
  have : Nonempty (Window c) := ⟨origin c⟩
  apply Vary.to_map
  intro v u hu
  have hl := ht.sub hs
  rw [sub_self] at hl
  have hu' := tendsto_subtype_rng.mp hu
  let z (n : ℕ) := T n + (u n).val
  have hz : Tendsto (fun n => z n - S n) along (𝓝 v.val) := by
    simpa [z] using (ht.add hu').sub hs
  by_cases he : ∀ᶠ n in along, z n ≤ S n
  · let W (n : ℕ) := projIcc (-c.r) 0 (neg_nonpos.mpr c.hr.le) (z n-S n)
    have hw : Tendsto W along (𝓝 v) := by
      apply tendsto_subtype_rng.mpr
      apply hz.congr'
      filter_upwards [he,hx] with n hn hxn
      have hm : z n-S n ∈ Icc (-c.r) 0 := ⟨by
        unfold z; linarith [(u n).2.1,hxn.1],sub_nonpos.mpr hn⟩
      exact (congrArg Subtype.val (projIcc_of_mem _ hm)).symm
    apply (hi.eval hw).congr'
    filter_upwards [he,hx] with n hn hxn
    have hm : z n-S n ∈ Icc (-c.r) 0 := ⟨by
      unfold z; linarith [(u n).2.1,hxn.1],sub_nonpos.mpr hn⟩
    change x n (S n + (W n).val) = x n (z n)
    simp [W,projIcc_of_mem _ hm]
  have hp := (along_not.mp he).mono fun _ hn => le_of_not_ge hn
  have hv : v = origin c := Subtype.ext (le_antisymm v.2.2
    (ge_of_tendsto hz (hp.mono fun _ hn => sub_nonneg.mpr hn)))
  rw [hv]
  apply (hi.eval (tendsto_const_nhds (x := origin c))).congr_dist
  have hzero := ((hi.norm.const_mul (grow K 1)).const_mul K).mul hz.abs
  rw [hv,show (origin c).val = 0 from rfl,abs_zero,mul_zero] at hzero
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hzero
  filter_upwards [hp,hx,hl.eventually_lt_const one_pos] with n hn hx' h1
  rw [dist_comm,dist_eq_norm,segment_at]
  exact (h n).increment hx' (fun a ha => (h n).grow
    (hx'.restrict le_rfl ha.1 ha.2) (by linarith [ha.2] : a - S n ≤ 1))
    ⟨hn,add_le_of_nonpos_right (u n).2.2⟩ (left_mem_Icc.mpr hx'.1)

/-- Keep one law at fixed absolute times, and compare solutions from
the later initial time. No continuity in time of the controls is used. -/
theorem LawBounds.continue_at (h : LawBounds F K) {y : Curve c}
    (hs : Tendsto S along (𝓝 s)) (hst : s < t)
    (hx : ∀ n, Forward (Solves F) (x n) (S n)) (hy : Solves F y s t)
    (hi : Tendsto (fun n => segment (x n) (S n)) along (𝓝 (segment y s))) :
    Tendsto (fun n => segment (x n) t) along (𝓝 (segment y t)) := by
  let q (n : ℕ) := max (S n) s
  have hq : Tendsto q along (𝓝 s) := by simpa [q] using hs.max (tendsto_const_nhds (x := s))
  have ha := moving_start (fun _ => h) hs hq
    (Eventually.of_forall fun n => hx n _ (le_max_left _ _)) hi
  have hb := (continuous_segment y).continuousAt.tendsto.comp hq
  have hw : Continuous (fun u => growthWeight K u t) := by unfold growthWeight; fun_prop
  have hz := (hw.continuousAt.tendsto.comp hq).mul ((ha.sub hb).norm.const_mul 2)
  rw [sub_self,norm_zero,mul_zero,mul_zero] at hz
  apply tendsto_const_nhds.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [hq.eventually_lt_const hst] with n hn
  rw [dist_comm,dist_eq_norm]
  exact h.segment_diff ((hx n).later (le_max_left _ _) t hn.le)
    (hy.restrict (le_max_right _ _) hn.le le_rfl)


end CyclicDelay
