module

public import Delay.Translate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Variation

variable {η : Arguments c} {x y : Curve c} {α a t ρ : ℝ}

abbrev retained (η : Arguments c) (ρ : ℝ) (x : Curve c) (t : ℝ) :=
  samples η (commonTime c t) x (fun _ => ρ*‖segment x t‖)

theorem trimmed_eq (η : Arguments c) (ρ : ℝ) (x : Curve c) (t : ℝ) :
    trimmedCount η ρ t (segment x t) = count (retained η ρ x t) :=
  congrArg count (history_segment η x ρ t)

theorem untrimmed_eq (η : Arguments c) (x : Curve c) (t : ℝ) :
    trimmedCount η 0 t (segment x t) = count (atTime η x t) :=
  congrArg count (history_zero_segment η x t)

theorem retained_valid {p : Sample c} (h : p ∈ retained η ρ x t) :
    p.time ∈ Icc (η.read p.row t) t ∧ p.value = x p.time p.row ∧ ρ*‖segment x t‖ < |p.value| :=
  ⟨h.1.1,h.1.2,h.2⟩

theorem count_scale_le (η : Arguments c) (ρ : ℝ) (x : Curve c) (t : ℝ) (hα : α ≠ 0) :
    count (retained η ρ (α • x) t) ≤ count (retained η ρ x t) := by
  apply count_compare
  rintro n _ ⟨ℓ,hℓ⟩
  let f (p : Sample c) := entry x p.row p.time
  have hh (p : Sample c) (hp : p ∈ retained η ρ (α • x) t) :
      f p ∈ retained η ρ x t ∧ p.value = α*(f p).value := by
    obtain ⟨hv,he,hs⟩ := retained_valid hp
    have he' : p.value = α*(f p).value := he
    refine ⟨⟨⟨hv,rfl⟩,?_⟩,he'⟩
    rw [segment_smul,norm_smul,Real.norm_eq_abs,he',abs_mul,mul_left_comm] at hs
    exact lt_of_mul_lt_mul_left hs (abs_nonneg α)
  refine ⟨fun p => ℓ (f p) + digit α,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hf,he⟩ := hh p hp
    rw [shade_add,he,mul_mul_mul_comm, mul_comm (shade (ℓ _)),mul_assoc]
    have h1 := hℓ.sign _ hf
    have h2 := digit_sign _ hα
    convert mul_pos h1 h2 using 1
    ring
  · intro p hp q hq he
    exact add_le_add_left (hℓ.order _ (hh _ hp).1 _ (hh _ hq).1 he) _
  · intro p hp q hq
    have := hℓ.width _ (hh _ hp).1 _ (hh _ hq).1
    omega

theorem trimmed_scale (η : Arguments c) (ρ : ℝ) (x : Curve c) (t : ℝ) (hα : α ≠ 0) :
    trimmedCount η ρ t (segment (α • x) t) = trimmedCount η ρ t (segment x t) := by
  rw [trimmed_eq,trimmed_eq]
  apply le_antisymm (count_scale_le _ _ _ _ hα)
  have hh := count_scale_le η ρ (α • x) t (inv_ne_zero hα)
  rwa [inv_smul_smul₀ hα] at hh

theorem trimmed_shift_le (η : Arguments c) (ρ : ℝ) (x : Curve c) (t h : ℝ) :
    trimmedCount (η.shift h) ρ t (segment (shiftCurve x h) t) ≤
      trimmedCount η ρ (t+h) (segment x (t+h)) := by
  rw [trimmed_eq,trimmed_eq]
  apply count_compare
  intro n _ hc
  let f (p : Sample c) : Sample c := ⟨p.row,p.time+h,p.value⟩
  obtain ⟨ℓ,hℓ⟩ := hc
  have hf (p : Sample c) (hp : p ∈ retained (η.shift h) ρ (shiftCurve x h) t) :
      f p ∈ retained η ρ x (t+h) := by
    obtain ⟨hv,he,hs⟩ := retained_valid hp
    rw [segment_shift] at hs
    exact ⟨⟨⟨sub_le_iff_le_add.mp hv.1,add_le_add_left hv.2 h⟩,he⟩,hs⟩
  refine ⟨ℓ ∘ f,fun p hp => hℓ.sign _ (hf p hp),?_,
    fun p hp q hq => hℓ.width _ (hf p hp) _ (hf q hq)⟩
  intro p hp q hq he
  apply hℓ.order _ (hf p hp) _ (hf q hq)
  exact loc_le.mpr ((loc_le.mp he).imp id fun hh => ⟨hh.1,add_le_add_left hh.2 h⟩)

theorem shift_cancel (η : Arguments c) (h : ℝ) : (η.shift h).shift (-h) = η := by
  cases η
  simp [Arguments.shift]

theorem trimmed_shift (η : Arguments c) (ρ : ℝ) (x : Curve c) (t h : ℝ) :
    trimmedCount (η.shift h) ρ t (segment (shiftCurve x h) t) =
      trimmedCount η ρ (t+h) (segment x (t+h)) := by
  apply le_antisymm (trimmed_shift_le _ _ _ _ _)
  have hh := trimmed_shift_le (η.shift h) ρ (shiftCurve x h) (t+h) (-h)
  rw [shift_cancel,segment_shift,add_neg_cancel_right,segment_shift] at hh
  rw [segment_shift]
  exact hh

theorem time_scale (η : Arguments c) (x : Curve c) (t : ℝ) (hα : α ≠ 0) :
    count (atTime η (α • x) t) = count (atTime η x t) := by
  rw [← untrimmed_eq,← untrimmed_eq,trimmed_scale _ _ _ _ hα]

theorem time_shift (η : Arguments c) (x : Curve c) (t h : ℝ) :
    count (atTime (η.shift h) (shiftCurve x h) t) = count (atTime η x (t+h)) := by
  rw [← untrimmed_eq,← untrimmed_eq,trimmed_shift]

theorem time_congr (η : Arguments c) (he : segment x t = segment y t) :
    count (atTime η x t) = count (atTime η y t) := by
  rw [← untrimmed_eq,← untrimmed_eq,he]

end Variation

end CyclicDelay
