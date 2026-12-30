module

public import Delay.DoubleGeometry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

variable {η : Arguments c} {j : Row c} {t s v h b a C u : ℝ}

def amount (c : Cycle) (h b C : ℝ) := (1+6*c.r*C)/((h/2)*b^2)

theorem amount_pos (c : Cycle) (hh : 0 < h) (hb : 0 < b) (hC : 0 ≤ C) :
    0 < amount c h b C := by
  have := c.hr
  unfold amount
  positivity

theorem impulse_lower {f : ℝ → ℝ} (hf : Continuous f) (hC : 0 ≤ C) (hh : 0 < h) (hb : 0 < b)
    (hu : u ≤ a) (hv : a+h ≤ v) (hl : v-u ≤ 6*c.r)
    (hbase : ∀ r ∈ Icc u v, -C ≤ f r)
    (hpad : ∀ r ∈ Icc (a+h/4) (a+3*h/4), amount c h b C * b^2 ≤ f r) :
    1 ≤ ∫ r in u..v, f r := by
  have hi := integral_lower (f := fun t => f t + C)
    (a := a+h/4) (b := a+3*h/4) (m := amount c h b C * b^2)
    (u := u) (v := v) (hf.add continuous_const)
    (by linarith) (by linarith) (by linarith)
    (fun r hr => by linarith [hbase r hr])
    (fun r hr => (hpad _ hr).trans (le_add_of_nonneg_right hC))
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at hi
  have he : amount c h b C * ((h/2)*b^2) = 1+6*c.r*C :=
    div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hl hC]

def boost₁ (c : Cycle) (h b : ℝ) := amount c h b (quadBound c)
def sideBound (c : Cycle) (h b : ℝ) := (1 + boost₁ c h b) * quadBound c
def boost₂ (c : Cycle) (h b : ℝ) := amount c h b (sideBound c h b)
def gainBound (c : Cycle) (h b : ℝ) := 1 + boost₁ c h b + boost₂ c h b

theorem boost₁_pos (c : Cycle) (hh : 0 < h) (hb : 0 < b) :
    0 < boost₁ c h b := amount_pos c hh hb (quad_pos c).le

theorem side_pos (c : Cycle) (hh : 0 < h) (hb : 0 < b) :
    0 < sideBound c h b := mul_pos (add_pos one_pos (boost₁_pos c hh hb)) (quad_pos c)

theorem boost₂_pos (c : Cycle) (hh : 0 < h) (hb : 0 < b) :
    0 < boost₂ c h b := amount_pos c hh hb (side_pos c hh hb).le

theorem gainBound_pos (c : Cycle) (hh : 0 < h) (hb : 0 < b) :
    0 < gainBound c h b := add_pos (add_pos one_pos (boost₁_pos c hh hb)) (boost₂_pos c hh hb)

def twoB (η : Arguments c) (hh : 0 < h) (b t s : ℝ) : ℝ :=
  1 + boost₁ c h b * pad hh (η.read (first c) t) s + boost₂ c h b * pad hh (t+h) s

theorem twoB_cont (η : Arguments c) (hh : 0 < h) (b t : ℝ) : Continuous (twoB η hh b t) :=
  (continuous_const.add (continuous_const.mul (pad_cont _ _))).add
    (continuous_const.mul (pad_cont _ _))

theorem twoB_ge (η : Arguments c) (hh : 0 < h) (hb : 0 < b) (t s : ℝ) :
    1 ≤ twoB η hh b t s := by
  unfold twoB
  exact (le_add_of_nonneg_right (mul_nonneg (boost₁_pos _ hh hb).le (pad_ge _ _ _))).trans
    (le_add_of_nonneg_right (mul_nonneg (boost₂_pos _ hh hb).le (pad_ge _ _ _)))

theorem twoB_le (η : Arguments c) (hh : 0 < h) (hb : 0 < b) (t s : ℝ) :
    |twoB η hh b t s| ≤ gainBound c h b := by
  rw [abs_of_nonneg (zero_le_one.trans (twoB_ge _ _ hb _ _))]
  exact add_le_add (add_le_add le_rfl
    (mul_le_of_le_one_right (boost₁_pos _ hh hb).le (pad_le _ _ _)))
    (mul_le_of_le_one_right (boost₂_pos _ hh hb).le (pad_le _ _ _))

theorem twoB_off (ht : DoubleSlot η j h b v t) (hh : 0 < h) (s : ℝ)
    (hs : 9*c.r ≤ |s-t|) : twoB η hh b t s = 1 := by
  have hr := (slot_limits ht hh).1
  have h₁ : s ≤ η.read (first c) t ∨ η.read (first c) t+h ≤ s := by
    rcases le_abs.mp hs with hl|hl
    · right; linarith [η.read_le (first c) t]
    · left; linarith [η.read_ge (first c) t]
  have h₂ : s ≤ t+h ∨ t+h+h ≤ s := by
    rcases le_abs.mp hs with hl|hl
    · right; linarith
    · left; linarith
  simp [twoB,pad_off hh h₁,pad_off hh h₂]

def twoF (η : Arguments c) (j : Row c) (hh : 0 < h) (b v t s : ℝ) : ℝ :=
  twoB η hh b t s * signal η j v t s

theorem twoF_cont (hη : Clocks η) (j : Row c) (hh : 0 < h) (b v t : ℝ) :
    Continuous (twoF η j hh b v t) :=
  (twoB_cont η hh b t).mul (signal_cont hη j v t)

theorem twoF_bound (ht : DoubleSlot η j h b v t) (hh : 0 < h) (hb : 0 < b) (s : ℝ) :
    |twoF η j hh b v t s| ≤ gainBound c h b * quadBound c := by
  rw [twoF,abs_mul]
  exact mul_le_mul (twoB_le η hh hb t s) (twoY_bound ht hh _) (abs_nonneg _)
    (gainBound_pos _ hh hb).le

theorem twoF_pre (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b)
    (hs : s ∈ Icc (t-5*c.r) (η.read (first c) t+h)) : b^2 ≤ twoF η j hh b v t s := by
  have he := signal_early hη ht hh hb hs
  exact he.trans (le_mul_of_one_le_left ((sq_nonneg _).trans he) (twoB_ge η hh hb t s))

theorem twoF_first_pad (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b)
    (hs : s ∈ Icc (η.read (first c) t+h/4) (η.read (first c) t+3*h/4)) :
    boost₁ c h b * b^2 ≤ twoF η j hh b v t s := by
  have he := signal_early hη ht hh hb (s := s)
    ⟨by linarith [hs.1,η.read_ge (first c) t,c.hr], by linarith [hs.2]⟩
  unfold twoF
  apply mul_le_mul _ he (sq_nonneg _) (zero_le_one.trans (twoB_ge _ _ hb _ _))
  rw [twoB,pad_on hh hs,mul_one]
  have := mul_nonneg (boost₂_pos c hh hb).le (pad_ge hh (t+h) s)
  linarith

theorem twoF_second_pad (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b) (hs : s ∈ Icc (t+h+h/4) (t+h+3*h/4)) :
    boost₂ c h b * b^2 ≤ -twoF η j hh b v t s := by
  have he := signal_late hη ht hh hb (s := s)
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [twoF,← mul_neg]
  apply mul_le_mul _ (le_neg.mpr he) (sq_nonneg _) (zero_le_one.trans (twoB_ge _ _ hb _ _))
  rw [twoB,pad_on hh hs,mul_one]
  have := mul_nonneg (boost₁_pos c hh hb).le (pad_ge hh (η.read (first c) t) s)
  linarith

theorem twoF_before (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b) (hs : s ∈ Icc (η.read (first c) t) (t+h)) :
    -quadBound c ≤ twoF η j hh b v t s := by
  rcases le_total s (η.read (first c) t+h) with hl|hl
  · exact ((neg_nonpos.mpr (quad_pos c).le).trans (sq_nonneg b)).trans
      (twoF_pre hη ht hh hb ⟨by linarith [hs.1,η.read_ge (first c) t,c.hr],hl⟩)
  · rw [twoF,twoB,pad_off hh (.inr hl),pad_off hh (.inl hs.2),mul_zero,mul_zero,add_zero,
      add_zero,one_mul]
    exact (abs_le.mp (twoY_bound ht hh _)).1

theorem twoF_upper (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b) (s : ℝ) : twoF η j hh b v t s ≤ sideBound c h b := by
  by_cases hs : s ∈ Icc (t+h) (t+2*h)
  · have hneg := (signal_late hη ht hh hb hs).trans (neg_nonpos.mpr (sq_nonneg _))
    exact (mul_nonpos_of_nonneg_of_nonpos
      (zero_le_one.trans (twoB_ge η hh hb t s)) hneg).trans (side_pos _ hh hb).le
  · have hoff : s ≤ t+h ∨ t+h+h ≤ s := by
      by_contra! he
      exact hs ⟨he.1.le,by linarith [he.2]⟩
    refine (mul_le_mul_of_nonneg_left
      ((abs_le.mp (twoY_bound ht hh (η.read j s))).2)
      (zero_le_one.trans (twoB_ge η hh hb t s))).trans ?_
    apply mul_le_mul_of_nonneg_right _ (quad_pos _).le
    simp only [twoB,pad_off hh hoff, mul_zero,add_zero]
    exact add_le_add le_rfl (mul_le_of_le_one_right (boost₁_pos _ hh hb).le (pad_le _ _ _))

end Prescribe

end CyclicDelay
