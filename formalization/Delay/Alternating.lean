module

public import Delay.OscTransfer

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

def phase (σ : ℝ) (i : ℕ) := σ*(-1:ℝ)^i

theorem phase_abs {σ : ℝ} (h : |σ| = 1) (i : ℕ) : |phase σ i| = 1 := by
  simp [phase,abs_mul,h]

theorem phase_step (σ : ℝ) (i : ℕ) : phase σ (i+1) = -phase σ i := by
  simp [phase,pow_succ]

theorem phase_scale (τ σ : ℝ) (i : ℕ) : phase (σ*τ) i = phase σ i*τ := by
  unfold phase; ring

def prior (a : ℝ) (T : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | i+1 => T i

/-- Strictly ordered interior samples, with a chosen initial orientation. -/
structure Alt (f : ℝ → ℝ) (a z σ : ℝ) (k : ℕ) (T : ℕ → ℝ) : Prop where
  sign : |σ| = 1
  inside : ∀ i < k, T i ∈ Ioo a z
  order : ∀ i, i+1 < k → T i < T (i+1)
  positive : ∀ i < k, 0 < phase σ i * f (T i)

variable {f g : ℝ → ℝ} {T U : ℕ → ℝ} {k i j : ℕ} {a z σ τ u v s : ℝ}

theorem Alt.ne (h : Alt f a z σ k T) (hi : i < k) : f (T i) ≠ 0 :=
  right_ne_zero_of_mul (h.positive i hi).ne'

theorem Alt.abs (h : Alt f a z σ k T) (hi : i < k) :
    phase σ i * f (T i) = |f (T i)| := sign_abs (phase_abs h.sign _) (h.positive _ hi)

theorem Alt.prior_lt (h : Alt f a z σ k T) (hi : i < k) :
    prior a T i < T i := by
  cases i with
  | zero => exact (h.inside _ hi).1
  | succ i => exact h.order i hi

theorem Alt.prior_le (h : Alt f a z σ k T) (hi : i ≤ k) :
    a ≤ prior a T i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact (h.inside i (by omega)).1.le

theorem Alt.last_le (h : Alt f a z σ k T) (ha : a ≤ z) : prior a T k ≤ z := by
  cases k with
  | zero => exact ha
  | succ k => exact (h.inside k (Nat.lt_succ_self _)).2.le

theorem Alt.increment (h : Alt f a z σ k T) (ha : f a = 0) (hi : i < k) :
    |f (T i)| ≤ phase σ i * (f (T i) - f (prior a T i)) := by
  rw [mul_sub,h.abs hi]
  apply le_sub_iff_add_le.mpr
  apply add_le_of_nonpos_right
  cases i with
  | zero => simp [prior,ha]
  | succ i =>
    rw [prior,phase_step,neg_mul]
    exact neg_nonpos.mpr (h.positive _ (by omega)).le

theorem Alt.transfer (h : Alt f a z σ k T) {ρ : ℝ → ℝ} (hm : StrictMono ρ)
    (ht : |τ| = 1) (he : ∀ i < k, 0 < (phase σ i * τ)*g (ρ (T i))) :
    Alt g (ρ a) (ρ z) (σ*τ) k (ρ ∘ T) := by
  refine ⟨by rw [abs_mul,h.sign,ht,mul_one],fun i hi =>
    ⟨hm (h.inside i hi).1,hm (h.inside i hi).2⟩,fun i hi => hm (h.order i hi),?_⟩
  intro i hi
  rw [phase_scale]
  exact he i hi

theorem Alt.on_gaps (h : Alt f a z σ k T)
    (hu : ∀ i < k, U i ∈ Ioo (prior a T i) (T i))
    (hp : ∀ i < k, 0 < phase σ i*g (U i)) : Alt g a z σ k U := by
  refine ⟨h.sign,fun i hi => ⟨(h.prior_le hi.le).trans_lt (hu i hi).1,
    (hu i hi).2.trans (h.inside i hi).2⟩,?_,hp⟩
  intro i hi
  exact (hu i (by omega)).2.trans (hu (i+1) hi).1

theorem alt_left (h : OscLeft f z) (ha : a < z) (hσ : |σ| = 1) (k : ℕ) :
    ∃ T, Alt f a z σ k T := by
  induction k generalizing a σ with
  | zero => exact ⟨fun _ => a,hσ,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨v,hv,hp⟩ := h a ha σ hσ
    obtain ⟨T,ht⟩ := ih hv.2 (show |-σ| = 1 by rw [abs_neg,hσ])
    refine ⟨prior v T,hσ,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact hv
      | succ i =>
        have he := ht.inside i (by omega)
        exact ⟨hv.1.trans he.1,he.2⟩
    · intro i hi
      cases i with
      | zero => exact (ht.inside 0 (by omega)).1
      | succ i => exact ht.order _ (by omega)
    · intro i hi
      cases i with
      | zero => simpa [phase,prior] using hp
      | succ i =>
        have he := ht.positive i (by omega)
        rw [prior,phase_step]
        simpa only [phase,neg_mul] using he

theorem alt_right (h : OscRight f a) (hz : a < z) (hσ : |σ| = 1) (k : ℕ) :
    ∃ T, Alt f a z σ k T := by
  induction k generalizing z with
  | zero => exact ⟨fun _ => a,hσ,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨v,hv,hp⟩ := h z hz _ (phase_abs hσ k)
    obtain ⟨T,ht⟩ := ih hv.1
    let U (j : ℕ) := if j = k then v else T j
    refine ⟨U,hσ,?_,?_,?_⟩
    · intro i hi
      by_cases he : i = k
      · rw [show U i = v from ite_eq_left he]; exact hv
      · rw [show U i = T i from ite_eq_right he]
        have hh := ht.inside i (by omega)
        exact ⟨hh.1,hh.2.trans hv.2⟩
    · intro i hi
      simp only [U,ite_eq_right (show i ≠ k by omega)]
      split
      · exact (ht.inside i (by omega)).2
      · exact ht.order _ (by omega)
    · intro i hi
      by_cases he : i = k
      · subst i; simpa [U] using hp
      · rw [show U i = T i from ite_eq_right he]; exact ht.positive _ (by omega)

def logSum (f : ℝ → ℝ) (k : ℕ) (T : ℕ → ℝ) :=
  ∑ i ∈ Finset.range k, Real.log |f (T i)|

end Chain

end CyclicDelay
