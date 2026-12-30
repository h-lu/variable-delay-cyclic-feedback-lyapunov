module

public import Delay.Alternating

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

variable {f g y : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {a z u v s t K D C τ σ : ℝ}
  {n i k : ℕ} {x Y : Vec} {T U : ℕ → ℝ}

/-- Logarithmic form of the product estimate. The linear error term
will telescope over the gaps, even if their ratios are unbounded. -/
theorem log_increment {A B d : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < d)
    (hK : 0 < K) (hD : 0 < D) (he : A ≤ 2*K*d*B) :
    Real.log A + Real.log D + 1 - (2*K*D)*d ≤ Real.log B := by
  have hh : A*D ≤ 2*K*D*d*B := by
    exact (mul_le_mul_of_nonneg_right he hD.le).trans_eq (by ring)
  have hg := Real.log_le_log (mul_pos ha hD) hh
  have hp : 0 < 2*K*D*d := by positivity
  rw [Real.log_mul ha.ne' hD.ne',Real.log_mul hp.ne' hb.ne'] at hg
  linarith only [hg,Real.log_le_sub_one_of_pos hp]

theorem log_telescope (h : Alt f a z σ k T) (ha : a ≤ z) (hC : 0 ≤ C)
    (he : ∀ i < k, Real.log |f (T i)| + Real.log D + 1 - C*(T i-prior a T i) ≤
      Real.log |g (U i)|) :
    logSum f k T + k*Real.log D + k - C*(z-a) ≤ logSum g k U := by
  have hsum := Finset.sum_le_sum (s := Finset.range k)
    (fun i hi => he i (Finset.mem_range.mp hi))
  have ht : (∑ i ∈ Finset.range k, (T i-prior a T i)) = prior a T k-a :=
    Finset.sum_range_sub (prior a T) k
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ht] at hsum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hsum
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub (h.last_le ha) le_rfl) hC) _).trans hsum

theorem Flux.backward_samples (h : Flux K φ f) (he : RateEq a z y (fun t => f t*g t))
    (ha : a ≤ z) (h₀ : y a = 0) (ht : Alt y a z σ k T) (hd : 0 < D) :
    ∃ U, Alt g a z σ k U ∧
      logSum y k T + k*Real.log D + k - 2*K*D*(z-a) ≤ logSum g k U := by
  have hk := h.pos
  have hu (i : ℕ) (hi : i < k) := h.sample he (ht.prior_le hi.le) (ht.prior_lt hi)
    (ht.inside _ hi).2.le (abs_pos.mpr (ht.ne hi)) (ht.increment h₀ hi)
  choose! U hU hp hU' using hu
  have hv := ht.on_gaps hU hp
  refine ⟨U,hv,log_telescope ht ha (by positivity) ?_⟩
  intro i hi
  have hh := hU' i hi
  rw [hv.abs hi] at hh
  exact log_increment (abs_pos.mpr (ht.ne hi)) (abs_pos.mpr (hv.ne hi))
    (sub_pos.mpr (ht.prior_lt hi)) hk hd hh.le

theorem Ladder.start_samples (h : Ladder n a z K φ x Y) (ht : Alt (x 0) a z σ k T) :
    Alt (Y 0) a z σ k T ∧ logSum (x 0) k T ≤ logSum (Y 0) k T + k*Real.log K := by
  obtain ⟨g,hg,hs⟩ := h.start
  have hy : Alt (Y 0) a z σ k T := by
    refine ⟨ht.sign,ht.inside,ht.order,?_⟩
    intro i hi
    rw [hs,mul_left_comm]; exact mul_pos (hg.pos _) (ht.positive _ hi)
  refine ⟨hy,?_⟩
  have hh (i : ℕ) (hi : i < k) :
      Real.log |x 0 (T i)| ≤ Real.log |Y 0 (T i)| + Real.log K := by
    have hp := abs_pos.mpr (hy.ne hi)
    rw [← Real.log_mul hp.ne' hg.size.ne']
    apply Real.log_le_log (abs_pos.mpr (ht.ne hi))
    rw [hs,abs_mul,abs_of_pos (hg.pos _),mul_comm _ K,← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _) (hg.one_le _)
  simpa only [logSum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    using Finset.sum_le_sum (s := Finset.range k) fun i hi => hh i (Finset.mem_range.mp hi)

theorem Ladder.sample_gain (h : Ladder n a z K φ x Y) (h₀ : ∀ i < n, x i a = 0)
    (ht : Alt (x 0) a z σ k T) (hd : 1 ≤ D) (hk : 2*K*D*(z-a)+1 ≤ k)
    (hi : i ≤ n) :
    ∃ U, Alt (Y i) a z σ k U ∧
      logSum (x 0) k T - k*Real.log K + i*(k*Real.log D+1) ≤ logSum (Y i) k U := by
  induction i with
  | zero =>
    obtain ⟨h',hl⟩ := h.start_samples ht
    exact ⟨T,h',by simpa using sub_le_iff_le_add.mpr hl⟩
  | succ i ih =>
    obtain ⟨U,hU,hb⟩ := ih (by omega)
    obtain ⟨f,hf,he⟩ := h.step _ hi
    obtain ⟨W,hw,hl⟩ := hf.backward_samples he h.time
      ((h.norm.zero_iff a).mp h₀ i hi) hU (zero_lt_one.trans_le hd)
    refine ⟨W,hw,?_⟩
    rw [Nat.cast_succ]
    linarith only [hk,hb,hl]

theorem Ladder.gain (h : Ladder n a z K φ x Y) (h₀ : ∀ i < n, x i a = 0)
    (ht : Alt (x 0) a z σ k T) (hd : 1 ≤ D) (hk : 2*K*D*(z-a)+1 ≤ k)
    (hn : 1 ≤ n) :
    ∃ U, Alt (x n) a z σ k U ∧
      logSum (x 0) k T + k*(Real.log D-Real.log K) + 1 ≤ logSum (x n) k U := by
  obtain ⟨U,hU,hu⟩ := h.sample_gain h₀ ht hd hk le_rfl
  rw [funext h.stop] at hU hu
  have hh := le_mul_of_one_le_left (add_nonneg
    (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hd)) zero_le_one)
    (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact ⟨U,hU,by linarith only [hh,hu]⟩

end Chain

end CyclicDelay
