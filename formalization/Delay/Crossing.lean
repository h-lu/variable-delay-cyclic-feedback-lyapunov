module

public import Delay.PairInternal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z s t τ : ℝ}

theorem first_not_last (c : Cycle) : first c ≠ lastRow c := by
  intro he
  have ht : 0 = c.m-1 := congrArg Fin.val he
  have := c.hm
  omega

theorem delta_modulus (c : Cycle) : |c.δ| = 1 := by
  rw [← (successor_last c).2,rowSign_abs]

theorem delta_twice (c : Cycle) (τ : ℝ) : τ*c.δ*c.δ = τ := by
  rw [mul_assoc,← sq,← sq_abs,delta_modulus,one_pow,mul_one]

/-- With no reverse term in row zero its driven zeros are strict crossings,
even at mere measurable regularity of the coefficients. -/
theorem ExactOn.cross_first (h : ExactOn η q b x a z) (ha : a < s) (hs : s ≤ z)
    (h₀ : x s (first c) = 0) (hτ : |τ| = 1) (hd : τ*drive η x (first c) s < 0) :
    (∀ᶠ u in 𝓝[<] s, 0 < τ*x u (first c)) ∧
    (s < z → ∀ᶠ u in 𝓝[>] s, τ*x u (first c) < 0) := by
  let i := first c
  let f (u : ℝ) := b.M*|x u i| + b.β*(τ*drive η x i u)
  have hc : Continuous f := (continuous_const.mul (continuous_coord x i).abs).add
    (continuous_const.mul (continuous_const.mul (h.clocks.continuous_drive x i)))
  have hn : f s < 0 := by
    simp only [f,i,h₀,abs_zero,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg b.hβ hd
  obtain ⟨C,hC,hC'⟩ := exists_between hn
  have hb : ∀ᵐ u, f u < C → τ*rhs q η u (segment x u) i ≤ C := by
    filter_upwards [(h.bounds.1 i).1.2,(h.bounds.1 i).2.2] with u hu hv
    intro hu'
    have hq : τ*drive η x i u ≤ 0 := by
      by_contra! hy
      exact (mul_nonneg b.pos.le (abs_nonneg (x u i)) |>.trans
        (le_add_of_nonneg_right (mul_nonneg b.hβ.le hy.le))).not_gt (hu'.trans hC')
    have hm := mul_le_mul_of_nonpos_right hv.1 hq
    have he : τ*(q.a i u*x u i) ≤ b.M*|x u i| := by
      apply (le_abs_self _).trans
      rw [abs_mul,hτ,one_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg _)
    rw [rhs_segment,backCoeff,dite_eq_left (show i.val = 0 from rfl),zero_mul,add_zero]
    unfold f at hu'
    linarith only [hm,he,hu']
  have he := eventual_interval (hc.continuousAt.eventually_lt continuousAt_const hC)
  have hx : x s i = 0 := h₀
  constructor
  · filter_upwards [Ioo_mem_nhdsLT ha,he.filter_mono nhdsWithin_le_nhds] with u hu hg
    rw [uIcc_of_ge hu.2.le] at hg
    have hi := h.increment_le hu.1.le hu.2.le hs i (σ := τ) (C := C) (by
      filter_upwards [hb] with v hv using fun ht => hv (hg _ ht))
    rw [hx,mul_zero,zero_sub] at hi
    exact neg_neg_iff_pos.mp (hi.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) hC'))
  · intro hz
    filter_upwards [Ioo_mem_nhdsGT hz,he.filter_mono nhdsWithin_le_nhds] with u hu hg
    rw [uIcc_of_le hu.1.le] at hg
    have hi := h.increment_le ha.le hu.1.le hu.2.le i (σ := τ) (C := C) (by
      filter_upwards [hb] with v hv using fun ht => hv (hg _ ht))
    rw [hx,mul_zero,sub_zero] at hi
    exact hi.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) hC')

namespace Variation

variable {T : Set (Sample c)} {d : Cut c} {u r : ℝ}

theorem toRight_last (η : Arguments c) (d : Cut c) (x : Curve c) :
    toRight η d x (lastRow c) = firstCopy x (η.read (first c) (d (lastRow c))) := by
  simp [toRight,firstCopy,(successor_last c).1]

theorem clear_first {v : ℝ} (h : ∀ p ∈ T, p.row = first c → r ≤ p.time) :
    Clear T (firstCopy x v) (firstCopy x r) := by
  intro p hp he
  obtain ⟨hl,hr⟩ := he
  rw [mark_lt] at hl hr
  simp only [firstCopy,entry,loc_lt] at hl hr
  rcases hr with hr|⟨_,hr|⟨he,ht⟩⟩
  · rcases hl with hl|⟨hl,_⟩ <;> omega
  · exact hr.not_ge (first_le _)
  · exact ht.not_ge (h _ hp he)

theorem clear_collapsed (h : ∀ p ∈ T, p.row ≠ first c) (hs : T ⊆ available η d x) :
    Clear T (firstCopy x u) (toRight η d x (first c)).next := by
  intro p hp he
  have he' : (current d x (first c)).loc < p.prev.loc := by
    have hl := mark_lt.mp he.1
    rcases hl with ht|⟨ht,_⟩
    · exact mark_lt.mpr (.inl (show (0:ℤ) < p.turn - 1 by
        change (1:ℤ) < p.turn at ht; omega))
    · have hr := lt_of_le_of_ne (first_le p.point.row) (Ne.symm (h _ hp))
      exact mark_lt.mpr (.inr ⟨show (0:ℤ) = p.turn - 1 by
        change (1:ℤ) = p.turn at ht; omega,loc_lt.mpr (.inl hr)⟩)
  exact (prev_lt_next.mpr he.2).not_ge (next_immediate (hs hp) he')

theorem earlier_first (hs : T ⊆ untrimmed η d x) (h₀ : x (lowerTime η d (first c)) (first c) = 0)
    (p : Sample c) (hp : p ∈ T) (hr : p.row = first c) :
    lowerTime η d (first c) < p.time := by
  have ht := (hs hp).1.1.1
  rw [hr] at ht
  refine ht.lt_of_ne fun he => abs_pos.mp (hs hp).2 ?_
  rw [(hs hp).1.2,hr,← he,h₀]

end Variation

end CyclicDelay
