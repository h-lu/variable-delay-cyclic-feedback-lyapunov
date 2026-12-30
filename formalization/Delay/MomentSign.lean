module

public import Delay.MomentRows

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation
namespace Moment

variable {f : Rows c} {n : ℕ} {ℓ : Row c → ℝ → ℤ} {a : ℤ}

theorem Labels.separating (h : Labels f n a ℓ) :
    ∃ b : ℝ, ∀ i z, Mark f i z →
      (ℓ i z = a → pos i z ≤ b) ∧ (a < ℓ i z → b ≤ pos i z) := by
  let S : Set ℝ := {v | ∃ i z, Mark f i z ∧ ℓ i z = a ∧ pos i z = v}
  have hb : BddAbove S := by
    refine ⟨(c.m:ℝ),?_⟩
    rintro _ ⟨i,z,hz,_,rfl⟩
    have hi : (i.val:ℝ)+1 ≤ c.m := by exact_mod_cast i.isLt
    unfold pos; linarith [hz.1.2]
  rcases S.eq_empty_or_nonempty with he|he
  · refine ⟨0,fun i z hz => ⟨fun hi => ?_,fun _ => add_nonneg (by positivity) hz.1.1.le⟩⟩
    have hh : pos i z ∈ S := ⟨i,z,hz,hi,rfl⟩
    rw [he] at hh
    exact hh.elim
  refine ⟨sSup S,fun i z hz => ⟨fun hi => le_csSup hb ⟨i,z,hz,hi,rfl⟩,fun hi => ?_⟩⟩
  apply csSup_le he
  rintro _ ⟨j,y,hy,hh,rfl⟩
  exact le_of_not_gt fun he' => hi.not_ge ((h.order _ _ hz _ _ hy he'.le).trans_eq hh)

theorem width.reduce (h : width f (n+1)) : ∃ b : ℝ, width (factor f b) n := by
  obtain ⟨a,ℓ,hl⟩ := h
  obtain ⟨b,hb⟩ := hl.separating
  refine ⟨b,a+1,fun i z => max (a+1) (ℓ i z),?_,
    fun i z hi j y hj he => max_le_max le_rfl (hl.order i z hi.old j y hj.old he),?_⟩
  · intro i z hz
    have he := hl.sign _ _ hz.old
    rcases (hl.range _ _ hz.old).1.eq_or_lt with ha|ha
    · have hu := lt_of_le_of_ne ((hb _ _ hz.old).1 ha.symm) hz.ne
      rw [ha.symm] at he
      change 0 < shade (max (a+1) (ℓ i z))*((pos i z-b)*f i z)
      rw [ha.symm,max_eq_left (by omega),shade_add,show shade 1 = -1 by simp [shade]]
      have hh := mul_pos (sub_pos.mpr hu) he
      linarith
    · have hu := lt_of_le_of_ne ((hb _ _ hz.old).2 ha) hz.ne.symm
      change 0 < shade (max (a+1) (ℓ i z))*((pos i z-b)*f i z)
      rw [max_eq_right (by omega),mul_left_comm]
      exact mul_pos (sub_pos.mpr hu) he
  · intro i z hz
    have he := (hl.range _ _ hz.old).2
    exact ⟨le_max_left _ _,max_le (by omega) (by omega)⟩

theorem first_power (hf : Live f) (h : width f 0) : power f 0 ≠ 0 := by
  obtain ⟨a,ℓ,hl⟩ := h
  let g (i : Row c) (z : ℝ) := shade a*f i z
  have hc (i : Row c) : Continuous (g i) := continuous_const.mul (f i).continuous
  have hp (i : Row c) (z : ℝ) (hz : Mark f i z) : 0 < g i z := by
    have hh := hl.sign _ _ hz
    have he := hl.range _ _ hz
    rw [show ℓ i z = a by simpa using he] at hh
    exact hh
  have hn (i : Row c) : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ g i z := by
    have hs : Ioo (0:ℝ) 1 ⊆ {z | 0 ≤ g i z} := by
      intro z hz
      by_cases he : f i z = 0
      · simp [g,he]
      exact (hp i z ⟨hz,he⟩).le
    rw [← closure_Ioo zero_ne_one]
    exact fun _ hz => (isClosed_le continuous_const (hc i)).closure_subset (closure_mono hs hz)
  have hh : 0 < shade a * power f 0 := by
    unfold power
    simp_rw [pow_zero,one_mul,Finset.mul_sum,← intervalIntegral.integral_const_mul]
    refine Finset.sum_pos' (fun i _ => intervalIntegral.integral_nonneg zero_le_one (hn i)) ?_
    obtain ⟨i,z,hz⟩ := hf
    exact ⟨i,Finset.mem_univ i,intervalIntegral.integral_pos zero_lt_one (hc i).continuousOn
      (fun y hy => hn i y (Ioc_subset_Icc_self hy)) ⟨z,Ioo_subset_Icc_self hz.1,hp i z hz⟩⟩
  exact right_ne_zero_of_mul hh.ne'

theorem detects (hf : Live f) (h : width f n) : ∃ k ≤ n, power f k ≠ 0 := by
  induction n generalizing f with
  | zero => exact ⟨0,le_rfl,first_power hf h⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := h.reduce
    obtain ⟨k,hk,hp⟩ := ih (hf.factor_live b) hb
    rw [power_factor] at hp
    by_contra! hz
    exact hp (by rw [hz _ (Nat.succ_le_succ hk),hz _ (by omega),mul_zero,sub_zero])

end Moment


end CyclicDelay
