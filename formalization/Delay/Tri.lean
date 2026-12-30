module

public import Delay.RateEq

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

/-- Components 0 through n-1 are dynamic. Component n stores the input. -/
abbrev Vec := ℕ → ℝ → ℝ

structure Tri where
  diag : Vec
  back : Vec
  up : Vec

def Tri.eval (A : Tri) (x : Vec) (i : ℕ) (r : ℝ) :=
  A.diag i r*x i r + A.back i r*x (i-1) r + A.up i r*x (i+1) r

/-- φ is a common lower bound for masses within this time coordinate.
It may depend on both endpoints, without a uniform inverse modulus. -/
structure Band (A : Tri) (n : ℕ) (K : ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  one : 1 ≤ K
  boundary : ∀ᵐ t, A.back 0 t = 0
  diag : ∀ i < n, InRange (A.diag i) (-K) K
  back : ∀ i < n, InRange (A.back i) 0 K
  up : ∀ i < n, InRange (A.up i) 0 K
  positive : ∀ a b, a < b → 0 < φ a b
  lower : ∀ i < n, ∀ a b, a < b → φ a b ≤ K * ∫ u in a..b, A.up i u

structure Motion (A : Tri) (n : ℕ) (a z : ℝ) (x : Vec) : Prop where
  time : a ≤ z
  cont : ∀ i ≤ n, Continuous (x i)
  row : ∀ i < n, RateEq a z (x i) (A.eval x i)

variable {A : Tri} {n i : ℕ} {φ : ℝ → ℝ → ℝ} {K a z L s t : ℝ}
  {x : Vec}

theorem Band.pos (h : Band A n K φ) : 0 < K := zero_lt_one.trans_le h.one

theorem Band.ae (h : Band A n K φ) (hi : i < n) :
    ∀ᵐ r, |A.diag i r| ≤ K ∧ A.back i r ∈ Icc 0 K ∧ A.up i r ∈ Icc 0 K := by
  filter_upwards [(h.diag _ hi).2,(h.back _ hi).2,(h.up _ hi).2] with r ha hc hb
  exact ⟨abs_le.mpr ha,hc,hb⟩

/-- At auxiliary times, solve a homogeneous chain in the given dimension m,
with unused rows fixed to their initial constants and a zero boundary input. -/
def pad (n : ℕ) (v : Row c → ℝ) (j : ℕ) : ℝ :=
  if h : j < n ∧ j < c.m then v ⟨j,h.2⟩ else 0

theorem pad_at (hn : n ≤ c.m) (hi : i < n) (v : Row c → ℝ) :
    pad n v i = v ⟨i,hi.trans_le hn⟩ := by
  rw [pad,dite_eq_left (And.intro hi (hi.trans_le hn))]

theorem pad_end (n : ℕ) (v : Row c → ℝ) : pad n v n = 0 := by simp [pad]

theorem pad_norm (n : ℕ) (v : Row c → ℝ) (i : ℕ) : |pad n v i| ≤ ‖v‖ := by
  rw [pad]
  split
  · exact norm_le_pi_norm v _
  · rw [abs_zero]; exact norm_nonneg _

theorem pad_sub (n : ℕ) (v w : Row c → ℝ) (i : ℕ) :
    pad n (v-w) i = pad n v i - pad n w i := by
  unfold pad
  split <;> simp

def padCurve (n : ℕ) (y : Curve c) : Vec := fun i t => pad n (y t) i

theorem pad_cont (n : ℕ) (y : Curve c) (i : ℕ) : Continuous (padCurve n y i) := by
  change Continuous (fun t => pad n (y t) i)
  by_cases h : i < n ∧ i < c.m
  · simp only [pad,dite_eq_left h]; exact continuous_coord _ _
  · simp only [pad,dite_eq_right h]; exact continuous_const

def auxiliary (c : Cycle) (A : Tri) (n : ℕ) : Law c := fun r H i =>
  if i.val < n then
    A.eval (fun j _ => pad n (H ⟨0,neg_nonpos.mpr c.hr.le,le_rfl⟩) j) i.val r else 0

theorem aux_segment (A : Tri) (n : ℕ) (y : Curve c) (r : ℝ) (i : Row c) :
    auxiliary c A n r (segment y r) i =
      if i.val < n then A.eval (padCurve n y) i.val r else 0 := by
  rw [auxiliary,segment_at]
  rfl

theorem Band.aux_bounds (h : Band A n K φ) (c : Cycle) :
    LawBounds (auxiliary c A n) (3*K) := by
  have hk := h.pos
  constructor
  · positivity
  · intro t i
    have hz (j) : pad n (c := c) 0 j = 0 := by simp [pad]
    simp [auxiliary,Tri.eval,hz]
  · intro y i
    simp_rw [aux_segment]
    by_cases hi : i.val < n
    · simp only [ite_eq_left hi,Tri.eval]
      exact (((h.diag _ hi).1.mul (pad_cont _ _ _).aemeasurable).add
        ((h.back _ hi).1.mul (pad_cont _ _ _).aemeasurable)).add
          ((h.up _ hi).1.mul (pad_cont _ _ _).aemeasurable)
    · simp only [ite_eq_right hi]; exact aemeasurable_const
  · intro i
    by_cases hi : i.val < n
    · filter_upwards [h.ae hi] with t ht
      intro H G
      let θ : Window c := ⟨0,neg_nonpos.mpr c.hr.le,le_rfl⟩
      have hb (r : ℝ) (hr : |r| ≤ K) (j : ℕ) :
          ‖r*pad n (H θ) j - r*pad n (G θ) j‖ ≤ K*‖H-G‖ := by
        rw [← mul_sub,← pad_sub,norm_mul]
        exact mul_le_mul hr ((pad_norm n ((H-G) θ) j).trans ((H-G).norm_coe_le_norm θ))
          (norm_nonneg _) hk.le
      simp only [auxiliary,ite_eq_left hi,Tri.eval]
      rw [add_sub_add_comm,add_sub_add_comm]
      apply (norm_add_le _ _).trans
      apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
      have hl := hb _ ht.1 i.val
      have hm := hb (A.back i.val t) (by rw [abs_of_nonneg ht.2.1.1]; exact ht.2.1.2) (i.val-1)
      have hr := hb (A.up i.val t) (by rw [abs_of_nonneg ht.2.2.1]; exact ht.2.2.2) (i.val+1)
      exact (add_le_add (add_le_add hl hm) hr).trans (by linarith)
    · exact Eventually.of_forall fun _ H G => by
        simp only [auxiliary,ite_eq_right hi,sub_zero,norm_zero]; positivity

theorem aux_motion (hn : n ≤ c.m) {y : Curve c} (h : Solves (auxiliary c A n) y a z) :
    Motion A n a z (padCurve n y) := by
  refine ⟨h.1,fun _ _ => pad_cont _ _ _,?_⟩
  intro i hi
  let j : Row c := ⟨i,hi.trans_le hn⟩
  have he : padCurve n y i = fun r => y r j := funext fun _ => pad_at hn hi _
  rw [he]
  apply (h.rateEq j).congr
  exact Eventually.of_forall fun u _ => by rw [aux_segment,ite_eq_left (show j.val < n from hi)]

end Chain

end CyclicDelay
