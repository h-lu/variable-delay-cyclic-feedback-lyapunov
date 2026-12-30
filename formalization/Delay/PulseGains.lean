module

public import Delay.PulseRows

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

variable {κ : ℝ}

/-- A regularized denominator that agrees with the unregularized one whenever
a positive correction is required. -/
def correction (κ y p w H : ℝ) : ℝ :=
  max H 0 / max (κ^2) (y^2 + (max p 0)^2 + (max w 0)^2)

theorem correction_bc {y p w H : ℝ → ℝ} (hk : 0 < κ)
    (hy : BC y) (hp : BC p) (hw : BC w) (hH : BC H) :
    BC (fun t => correction κ (y t) (p t) (w t) (H t)) := by
  apply (hH.max (const_bc 0)).div _ (sq_pos_of_pos hk) (fun _ => le_max_left _ _)
  exact continuous_const.max
    (((hy.cont.pow 2).add ((hp.cont.max continuous_const).pow 2)).add
      ((hw.cont.max continuous_const).pow 2))

theorem correction_nonneg (_hk : 0 < κ) (y p w H : ℝ) :
    0 ≤ correction κ y p w H :=
  div_nonneg (le_max_right _ _) ((sq_nonneg _).trans (le_max_left _ _))

theorem positivePart_sq (z : ℝ) : max z 0 * z = (max z 0)^2 := by
  rcases le_total z 0 with h|h
  · simp [max_eq_right h]
  · rw [max_eq_left h, sq]

theorem correction_eq (hk : 0 < κ) (y p w H : ℝ)
    (h : 0 < H → κ ≤ |y| ∨ κ ≤ p ∨ κ ≤ w) :
    correction κ y p w H * (y^2 + max p 0 * p + max w 0 * w) = max H 0 := by
  unfold correction
  rw [positivePart_sq, positivePart_sq]
  rcases le_or_gt H 0 with hn|hn
  · simp [max_eq_right hn]
  have hd : κ^2 ≤ y^2 + (max p 0)^2 + (max w 0)^2 := by
    rcases h hn with he|he|he
    · have hh := pow_le_pow_left₀ hk.le he 2
      rw [sq_abs] at hh
      linarith [sq_nonneg (max p 0), sq_nonneg (max w 0)]
    · have hh := pow_le_pow_left₀ hk.le (he.trans (le_max_left p 0)) 2
      linarith [sq_nonneg y, sq_nonneg (max w 0)]
    · have hh := pow_le_pow_left₀ hk.le (he.trans (le_max_left w 0)) 2
      linarith [sq_nonneg y, sq_nonneg (max p 0)]
  rw [max_eq_right hd, div_mul_cancel₀ _ ((sq_pos_of_pos hk).trans_le hd).ne']

theorem positivePart_sub (z : ℝ) : max z 0 - max (-z) 0 = z := by
  rcases le_total z 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), sub_neg_eq_add, zero_add]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

/-- At a small output, each sign must either be available from one of the two
inputs or be excluded by a uniform margin in the prescribed slope. -/
def Feasible (κ y p w dy : ℝ) : Prop :=
  |y| < κ → (κ ≤ p ∨ κ ≤ w ∨ dy ≤ -κ) ∧ (κ ≤ -p ∨ κ ≤ -w ∨ κ ≤ dy)

theorem realize_two {y p w dy : ℝ → ℝ} (hk : 0 < κ)
    (hy : BC y) (hp : BC p) (hw : BC w) (hd : BC dy)
    (he : ∀ t, Feasible κ (y t) (p t) (w t) (dy t)) :
    ∃ a b d : ℝ → ℝ, BC a ∧ BC b ∧ BC d ∧ Positive b ∧ Positive d ∧
      ∀ t, dy t = a t * y t + d t * p t + b t * w t := by
  obtain ⟨M,hM,hpw⟩ := (hp.add hw).upper
  let ε := (κ/2)/M
  have hε : 0 < ε := by unfold ε; positivity
  let H (t : ℝ) := dy t - ε * (p t + w t)
  have hH : BC H := hd.sub ((const_bc ε).mul (hp.add hw))
  have hbound (t : ℝ) : |ε * (p t + w t)| ≤ κ/2 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hpw t) hε.le).trans_eq
      (div_mul_cancel₀ _ hM.ne')
  let P (t : ℝ) := correction κ (y t) (p t) (w t) (H t)
  let N (t : ℝ) := correction κ (y t) (-p t) (-w t) (-H t)
  have hP : BC P := correction_bc hk hy hp hw hH
  have hN : BC N := correction_bc hk hy hp.neg hw.neg hH.neg
  let gain (f : ℝ → ℝ) (t : ℝ) := ε + P t * max (f t) 0 + N t * max (-f t) 0
  have hg (f : ℝ → ℝ) (hf : BC f) : BC (gain f) :=
    ((const_bc ε).add (hP.mul (hf.max (const_bc 0)))).add
      (hN.mul (hf.neg.max (const_bc 0)))
  have hpos (f : ℝ → ℝ) : Positive (gain f) := by
    refine ⟨ε,hε,fun t => ?_⟩
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (correction_nonneg hk _ _ _ _) (le_max_right _ _)))
      (le_add_of_nonneg_right (mul_nonneg (correction_nonneg hk _ _ _ _) (le_max_right _ _)))
  refine ⟨_,gain w,gain p,(hP.sub hN).mul hy,hg _ hw,hg _ hp,hpos _,hpos _,fun t => ?_⟩
  have hplus : P t * ((y t)^2 + max (p t) 0 * p t + max (w t) 0 * w t) = max (H t) 0 := by
    apply correction_eq hk
    intro hh
    by_cases h : κ ≤ |y t|
    · exact .inl h
    rcases (he t (lt_of_not_ge h)).1 with r|r|r
    · exact .inr (.inl r)
    · exact .inr (.inr r)
    · unfold H at hh
      linarith [(abs_le.mp (hbound t)).1]
  have hminus : N t * ((y t)^2 + max (-p t) 0 * -p t + max (-w t) 0 * -w t) =
      max (-H t) 0 := by
    apply correction_eq hk
    intro hh
    by_cases h : κ ≤ |y t|
    · exact .inl h
    rcases (he t (lt_of_not_ge h)).2 with r|r|r
    · exact .inr (.inl r)
    · exact .inr (.inr r)
    · unfold H at hh
      linarith [(abs_le.mp (hbound t)).2]
  have hid := positivePart_sub (H t)
  rw [← hplus, ← hminus] at hid
  dsimp only [gain]
  change _ = (P t-N t)*y t*y t + _ + _
  change _ = dy t - ε*(p t+w t) at hid
  linarith only [hid]

theorem realize_one {p dp forcing : ℝ → ℝ} (hk : 0 < κ)
    (hp : BC p) (hd : BC dp) (hf : BC forcing)
    (he : ∀ t, |p t| < κ → dp t = forcing t) :
    ∃ a : ℝ → ℝ, BC a ∧ ∀ t, dp t = a t * p t + forcing t := by
  let a (t : ℝ) := ((dp t - forcing t) * p t) / max (κ^2) (p t ^ 2)
  refine ⟨a, ((hd.sub hf).mul hp).div (continuous_const.max (hp.cont.pow 2))
    (sq_pos_of_pos hk) (fun _ => le_max_left _ _), fun t => ?_⟩
  rcases lt_or_ge |p t| κ with hh|hh
  · simp [a, he _ hh]
  · have h := pow_le_pow_left₀ hk.le hh 2
    rw [sq_abs] at h
    have hn := ((sq_pos_of_pos hk).trans_le h).ne'
    unfold a
    rw [max_eq_right h,div_mul_eq_mul_div,mul_assoc,← pow_two,mul_div_cancel_right₀ _ hn,
      sub_add_cancel]

end Prescribe

end CyclicDelay
