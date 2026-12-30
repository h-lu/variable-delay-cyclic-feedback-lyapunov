module

public import Delay.Cap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

/-- One family of tests with a positive scale K and nonnegative slack ρ.
Zero automatically passes at every permitted parity. -/
structure Test (η : Arguments c) (K ρ : ℝ) (k : ℕ) (t : ℝ) (φ : History c) : Prop where
  active : Visible η t φ (‖φ‖/K)
  regular : Relaxed φ K ρ
  count : trimmedCount η ρ t φ ≤ (k:ℕ∞)

variable {η : Arguments c} {φ : History c} {x : Curve c}
  {K H ρ δ t C α : ℝ} {k j : ℕ}

theorem Test.zero (η : Arguments c) (K ρ : ℝ) (hk : parity c k) (t : ℝ) :
    Test η K ρ k t 0 := by
  constructor
  · exact ⟨first c,t,⟨sub_nonpos.mp (η.band _ _).2,le_rfl⟩,by simp⟩
  · simp [Relaxed]
  · apply count_le _ hk
    have he : historySamples η ρ t 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have hh := hp.2
      rw [hp.1.2] at hh
      change ρ*‖(0:History c)‖ < |(0:ℝ)| at hh
      simp at hh
    rw [he]
    exact colorable_empty _ _

theorem Test.active_segment (h : Test η K ρ k t (segment x t)) :
    Reaches η x t (‖segment x t‖/K) := (visible_segment _ _ _ _).mp h.active

theorem Test.live (h : Test η K ρ k t (segment x t)) (hk : 0 < K) (hx : segment x t ≠ 0) :
    Active η x t := h.active_segment.active (div_pos (norm_pos_iff.mpr hx) hk)

theorem Test.level (h : Test η K ρ k t φ) (hkj : k ≤ j) : Test η K ρ j t φ :=
  ⟨h.active,h.regular,h.count.trans (ENat.natCast_le_natCast.mpr hkj)⟩

theorem trimmed_mono (η : Arguments c) (t : ℝ) (φ : History c) (h : δ ≤ ρ) :
    trimmedCount η ρ t φ ≤ trimmedCount η δ t φ :=
  count_mono fun _ hp => ⟨hp.1,(mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt hp.2⟩

theorem Test.relax (h : Test η H δ k t φ) (hh : 0 < H) (hK : H ≤ K) (hρ : δ ≤ ρ) :
    Test η K ρ k t φ := by
  obtain ⟨i,u,hu,hv⟩ := h.active
  refine ⟨⟨i,u,hu,(div_le_div_of_nonneg_left (norm_nonneg _) hh hK).trans hv⟩,?_,
    (trimmed_mono _ _ _ hρ).trans h.count⟩
  intro θ ψ
  exact (h.regular θ ψ).trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hK (abs_nonneg _)) hρ) (norm_nonneg _))

theorem Relaxed.scale (h : Relaxed φ K ρ) (α : ℝ) : Relaxed (α • φ) K ρ := by
  intro θ ψ
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,← smul_sub,norm_smul,norm_smul,
    mul_left_comm _ ‖α‖]
  exact mul_le_mul_of_nonneg_left (h θ ψ) (norm_nonneg _)

theorem Reaches.mono (h : Reaches η x t C) (hle : δ ≤ C) : Reaches η x t δ := by
  obtain ⟨i,u,hu,hh⟩ := h
  exact ⟨i,u,hu,hle.trans hh⟩

theorem Reaches.scale (h : Reaches η x t C) (α : ℝ) : Reaches η (α • x) t (|α| * C) := by
  obtain ⟨i,u,hu,hh⟩ := h
  refine ⟨i,u,hu,?_⟩
  rw [ContinuousMap.smul_apply,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem Test.smul_segment (h : Test η K ρ k t (segment x t)) (hα : α ≠ 0) :
    Test η K ρ k t (segment (α • x) t) := by
  refine ⟨(visible_segment _ _ _ _).mpr ?_,h.regular.scale α,?_⟩
  · rw [segment_smul,norm_smul,Real.norm_eq_abs,mul_div_assoc]
    exact h.active_segment.scale _
  · rw [trimmed_scale _ _ _ _ hα]; exact h.count

theorem Test.smul (h : Test η K ρ k t φ) (hα : α ≠ 0) :
    Test η K ρ k t (α • φ) := by
  have hh : Test η K ρ k t (segment (extendHistory t φ) t) := by rwa [extendHistory_at]
  simpa only [segment_smul,extendHistory_at] using hh.smul_segment hα

theorem test_scale (hα : α ≠ 0) :
    Test η K ρ k t (α • φ) ↔ Test η K ρ k t φ :=
  ⟨fun h => by simpa only [inv_smul_smul₀ hα] using h.smul (inv_ne_zero hα),
    fun h => h.smul hα⟩

theorem reaches_shift (η : Arguments c) (x : Curve c) (t h C : ℝ) :
    Reaches (η.shift h) (shiftCurve x h) t C ↔ Reaches η x (t+h) C := by
  constructor
  · rintro ⟨i,r,hr,he⟩
    exact ⟨i,r+h,⟨sub_le_iff_le_add.mp hr.1,add_le_add_left hr.2 h⟩,he⟩
  · rintro ⟨i,r,hr,he⟩
    exact ⟨i,r-h,⟨sub_le_sub hr.1 le_rfl,sub_le_iff_le_add.mpr hr.2⟩,
      by simpa only [shiftCurve,ContinuousMap.coe_mk,sub_add_cancel] using he⟩

theorem test_shift (η : Arguments c) (K ρ : ℝ) (k : ℕ) (t h : ℝ) (x : Curve c) :
    Test (η.shift h) K ρ k t (segment (shiftCurve x h) t) ↔
      Test η K ρ k (t+h) (segment x (t+h)) := by
  have hv := (visible_segment (η.shift h) (shiftCurve x h) t (‖segment (shiftCurve x h) t‖/K)).trans
    ((reaches_shift _ _ _ _ _).trans (by
      rw [segment_shift]
      exact (visible_segment _ _ _ _).symm :
        Reaches η x (t+h) (‖segment (shiftCurve x h) t‖/K) ↔
          Visible η (t+h) (segment x (t+h)) (‖segment x (t+h)‖/K)))
  constructor
  · intro g
    exact ⟨hv.mp g.active,by rw [← segment_shift]; exact g.regular,
      (trimmed_shift η ρ x t h).symm.trans_le g.count⟩
  · intro g
    exact ⟨hv.mpr g.active,by rw [segment_shift]; exact g.regular,
      (trimmed_shift η ρ x t h).trans_le g.count⟩

theorem test_shift_history (η : Arguments c) (K ρ : ℝ) (k : ℕ) (t h : ℝ) (φ : History c) :
    Test (η.shift h) K ρ k t φ ↔ Test η K ρ k (t+h) φ := by
  simpa only [segment_shift,extendHistory_at] using test_shift η K ρ k t h (extendHistory (t+h) φ)

end CyclicDelay
