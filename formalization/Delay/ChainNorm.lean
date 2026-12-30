module

public import Delay.Reduction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

def Small (n : ℕ) (x : Vec) (t R : ℝ) := ∀ i < n, |x i t| ≤ R

theorem small_zero {x : Vec} {n : ℕ} {t : ℝ} :
    Small n x t 0 ↔ ∀ i < n, x i t = 0 := by simp [Small]

def EquivBound (n : ℕ) (P : ℝ) (x y : Vec) :=
  ∀ t R, 0 ≤ R → (Small n x t R → Small n y t (P*R)) ∧
    (Small n y t R → Small n x t (P*R))

def prepend (f : ℝ → ℝ) (y : Vec) : Vec
  | 0 => f
  | i+1 => y i

variable {A : Tri} {n i : ℕ} {K a z V W t R P : ℝ} {x v y : Vec}

theorem EquivBound.zero_iff (h : EquivBound n P x y) (t : ℝ) :
    (∀ i < n, x i t = 0) ↔ ∀ i < n, y i t = 0 := by
  have hh := h t 0 le_rfl
  rw [mul_zero,small_zero,small_zero] at hh
  exact ⟨hh.1,hh.2⟩

theorem Reference.rescale_le (hv : Reference A n a z V v) (x : Vec) (i : ℕ) (t : ℝ) :
    |rescale n v x i t| ≤ V*|x i t| := by
  rw [rescale,div_eq_inv_mul]
  exact (hv.factor i).inv.bound_mul t _

theorem Reference.unscale_le (hv : Reference A n a z V v) (x : Vec) (i : ℕ) (t : ℝ) :
    |x i t| ≤ V*|rescale n v x i t| := by
  have he := (hv.factor i).bound_mul t (rescale n v x i t)
  rwa [rescale,mul_div_cancel₀ _ ((hv.factor i).pos _).ne'] at he

theorem Reference.diff_small (hv : Reference A (n+1) a z V v)
    (hx : Small (n+1) x t R) : Small n (diff (n+1) v x) t (2*V*R) := by
  have hr (j) (hj : j < n+1) : |rescale (n+1) v x j t| ≤ V*R :=
    (hv.rescale_le _ _ _).trans (mul_le_mul_of_nonneg_left (hx _ hj) (zero_le_one.trans hv.one))
  intro i hi
  rw [diff,ite_eq_left (show i+1 < n+1 by omega)]
  apply (abs_sub _ _).trans
  linarith [hr (i+1) (by omega),hr i (by omega)]

theorem reconstruct (ht : |rescale (n+1) v x 0 t| ≤ R)
    (hd : Small n (diff (n+1) v x) t P) (hi : i < n+1) :
    |rescale (n+1) v x i t| ≤ R+(i:ℝ)*P := by
  induction i with
  | zero => simpa using ht
  | succ i ih =>
    have he := hd i (by omega)
    rw [diff,ite_eq_left (show i+1 < n+1 by omega)] at he
    rw [Nat.cast_succ]
    have hb := abs_sub_le (rescale (n+1) v x (i+1) t) (rescale (n+1) v x i t) 0
    rw [sub_zero,sub_zero] at hb
    linarith [ih (by omega)]

theorem Reference.prepend_bounds (hv : Reference A (n+1) a z V v)
    (h : EquivBound n W (diff (n+1) v x) y) (hw : 1 ≤ W)
    (h₁ : V ≤ P) (h₂ : W*(2*V) ≤ P) (h₃ : V*(1+n*W) ≤ P) :
    EquivBound (n+1) P x (prepend (rescale (n+1) v x 0) y) := by
  have hV := zero_le_one.trans hv.one
  intro t R hr
  constructor
  · intro hx i hi
    cases i with
    | zero =>
      exact (hv.rescale_le x 0 t).trans (mul_le_mul h₁ (hx _ (by omega)) (abs_nonneg _) (hV.trans h₁))
    | succ i =>
      have he := (h t (2*V*R) (by positivity)).1 (hv.diff_small hx) i (by omega)
      rw [← mul_assoc] at he
      exact he.trans (mul_le_mul_of_nonneg_right h₂ hr)
  · intro hy i hi
    have hy' : Small n y t R := fun j hj => hy (j+1) (by omega)
    have hd := (h t R hr).2 hy'
    have he := reconstruct (show |rescale (n+1) v x 0 t| ≤ R from hy 0 (by omega)) hd hi
    have hh : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hi
    have hm := mul_le_mul_of_nonneg_right hh (mul_nonneg (zero_le_one.trans hw) hr)
    apply (hv.unscale_le _ _ _).trans
    calc
      _ ≤ V*(R+n*(W*R)) := mul_le_mul_of_nonneg_left (he.trans (by linarith)) hV
      _ = (V*(1+n*W))*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ hr

end Chain

end CyclicDelay
