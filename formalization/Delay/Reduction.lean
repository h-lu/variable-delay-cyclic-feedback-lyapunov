module

public import Delay.Factor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

def left (A : Tri) (n : ℕ) (v : Vec) (i : ℕ) (t : ℝ) :=
  A.back i t*(scale n v (i-1) t/scale n v i t)

def right (A : Tri) (n : ℕ) (v : Vec) (i : ℕ) (t : ℝ) :=
  A.up i t*(scale n v (i+1) t/scale n v i t)

def reduced (A : Tri) (n : ℕ) (v : Vec) : Tri where
  diag i t := -(left A n v (i+1) t + right A n v i t)
  back := left A n v
  up i := right A n v (i+1)

def rescale (n : ℕ) (v x : Vec) (i : ℕ) (t : ℝ) := x i t / scale n v i t

/-- The terminal difference is the original input. -/
def diff (n : ℕ) (v x : Vec) (i : ℕ) (t : ℝ) :=
  rescale n v x (i+1) t - if i+1 < n then rescale n v x i t else 0

variable {A : Tri} {n i : ℕ} {φ : ℝ → ℝ → ℝ} {K a z V s t : ℝ}
  {x v : Vec}

theorem left_range (hb : Band A n K φ) (hv : Reference A n a z V v) (hi : i < n) :
    InRange (left A n v i) 0 (K*(V*V)) :=
  nonnegative_scale (hb.back _ hi) ((hv.factor (i-1)).div (hv.factor i))

theorem right_flux (hb : Band A n K φ) (hv : Reference A n a z V v) (hi : i < n) :
    Flux (K*(V*V)) φ (right A n v i) :=
  (hb.flux hi).mul ((hv.factor (i+1)).div (hv.factor i))

theorem left_vanish (hb : Band A n K φ) (v : Vec) : ∀ᵐ t, left A n v 0 t = 0 := by
  filter_upwards [hb.boundary] with r hr
  rw [left,hr,zero_mul]

theorem Band.reduced_band (hb : Band A (n+1) K φ) (hv : Reference A (n+1) a z V v) :
    Band (reduced A (n+1) v) n (2*(K*(V*V))) φ := by
  have hk := one_le_mul_of_one_le_of_one_le hb.one (one_le_mul_of_one_le_of_one_le hv.one hv.one)
  have hu : K*(V*V) ≤ 2*(K*(V*V)) := by linarith
  refine ⟨hk.trans hu,left_vanish hb v,?_,?_,?_,hb.positive,?_⟩
  · intro i hi
    have hl := left_range hb hv (Nat.succ_lt_succ hi)
    have hr := (right_flux hb hv (show i < n+1 by omega)).range
    refine ⟨(hl.1.add hr.1).neg,?_⟩
    filter_upwards [hl.2,hr.2] with r h₁ h₂
    simp only [reduced,mem_Icc]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  · intro i hi
    have hl := left_range hb hv (show i < n+1 by omega)
    exact ⟨hl.1,hl.2.mono fun _ h => ⟨h.1,h.2.trans hu⟩⟩
  · intro i hi
    exact ((right_flux hb hv (Nat.succ_lt_succ hi)).weaken hu).range
  · intro i hi
    exact ((right_flux hb hv (Nat.succ_lt_succ hi)).weaken hu).lower

theorem rescale_active (v x : Vec) (hi : i < n) (t : ℝ) :
    rescale n v x i t = x i t / v i t := by rw [rescale,scale,ite_eq_left hi]

theorem diff_end (n : ℕ) (v x : Vec) (t : ℝ) : diff (n+1) v x n t = x (n+1) t := by
  simp [diff,rescale,scale]

theorem diff_internal (v x : Vec) (hi : i+1 < n) (t : ℝ) :
    diff n v x i t = x (i+1) t / v (i+1) t - x i t / v i t := by
  rw [diff,ite_eq_left hi,rescale_active _ _ hi,rescale_active _ _ (by omega)]

theorem Reference.ne (hv : Reference A n a z V v) (hi : i < n) (t) : v i t ≠ 0 :=
  ((inv_pos.mpr (zero_lt_one.trans_le hv.one)).trans_le (hv.bounds _ hi t).1).ne'

theorem right_identity (hv : Reference A n a z V v) (hi : i < n) (x : Vec) (t : ℝ) :
    (A.up i t*x (i+1) t*v i t - x i t*(A.up i t*v (i+1) t))/v i t^2 =
      right A n v i t*diff n v x i t := by
  have hn := hv.ne hi t
  by_cases he : i+1 < n
  · rw [right,diff_internal _ _ he,scale,ite_eq_left he,scale,ite_eq_left hi]
    have hn' := hv.ne he t
    field_simp
  · have he' : i+1 = n := by omega
    simp only [right,diff,rescale,scale,ite_eq_right he,ite_eq_left hi,sub_zero,div_one]
    rw [show v (i+1) t = 0 by rw [he',hv.stop]]
    field_simp
    ring

theorem left_identity (hv : Reference A n a z V v) (hi : i < n)
    (hz : A.back 0 t = 0) (x : Vec) :
    (A.back i t*x (i-1) t*v i t - x i t*(A.back i t*v (i-1) t))/v i t^2 =
      -(left A n v i t*diff n v x (i-1) t) := by
  by_cases he : i = 0
  · simp [he,hz,left]
  have hp : i-1+1 = i := by omega
  have hp' : i-1 < n := by omega
  rw [left,diff_internal _ _ (show i-1+1 < n by omega),hp,scale,ite_eq_left hp',
    scale,ite_eq_left hi]
  have hn := hv.ne hi t
  have hn' := hv.ne hp' t
  field_simp
  ring

theorem rescale_row (hb : Band A n K φ) (hv : Reference A n a z V v)
    (hx : Motion A n a z x) (hi : i < n) :
    RateEq a z (rescale n v x i) (fun t =>
      right A n v i t*diff n v x i t - left A n v i t*diff n v x (i-1) t) := by
  rw [show rescale n v x i = (fun t => x i t / v i t) from funext (rescale_active _ _ hi)]
  apply ((hx.row _ hi).div (hv.row _ hi) hx.time
    (inv_pos.mpr (zero_lt_one.trans_le hv.one)) (fun r _ => hv.bounds i hi r)).congr
  filter_upwards [hb.boundary] with t ht
  intro _
  simp only [Tri.eval]
  rw [← right_identity hv hi,sub_eq_add_neg _ (left A n v i t*diff n v x (i-1) t),← left_identity hv hi ht]
  ring

theorem diff_motion (hb : Band A (n+1) K φ) (hv : Reference A (n+1) a z V v)
    (hx : Motion A (n+1) a z x) :
    Motion (reduced A (n+1) v) n a z (diff (n+1) v x) := by
  refine ⟨hx.time,?_,?_⟩
  · intro i hi
    have hc (j) (hj : j ≤ n+1) : Continuous (rescale (n+1) v x j) :=
      (hx.cont j hj).div (hv.factor _).cont (fun r => ((hv.factor _).pos r).ne')
    change Continuous (fun t => rescale _ v x (i+1) t - _)
    by_cases hi' : i+1 < n+1
    · simp only [ite_eq_left hi']; exact (hc _ (by omega)).sub (hc _ (by omega))
    · simp only [ite_eq_right hi',sub_zero]; exact hc _ (by omega)
  intro i hi
  have he : diff (n+1) v x i =
      (fun t => rescale (n+1) v x (i+1) t - rescale (n+1) v x i t) :=
    funext fun t => by rw [diff,ite_eq_left (show i+1 < n+1 by omega)]
  rw [he]
  apply ((rescale_row hb hv hx (Nat.succ_lt_succ hi)).sub
    (rescale_row hb hv hx (show i < n+1 by omega))).congr
  exact Eventually.of_forall fun r _ => by
    simp only [Tri.eval,reduced,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    ring

end Chain

end CyclicDelay
