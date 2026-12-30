module

public import Delay.Budget

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Envelope

/-! Scalar intervals of possible velocities. The multiplier used below
chooses all three coefficients simultaneously, even when some inputs vanish. -/

def mid (b : Bounds) := (b.M+b.β)/2
def rad (b : Bounds) := (b.M-b.β)/2
def half (b : Bounds) := b.M/2
def center (b : Bounds) (l r : ℝ) := half b*l+mid b*r
def width (b : Bounds) (v l r : ℝ) := b.M*|v|+half b*|l|+rad b*|r|
def cap (b : Bounds) (σ v l r : ℝ) := σ*center b l r + width b v l r

variable {b : Bounds} {v l r σ a d e y w : ℝ}

theorem rad_nonneg (b : Bounds) : 0 ≤ rad b := by unfold rad; linarith [b.hβM]
theorem half_pos (b : Bounds) : 0 < half b := _root_.half_pos (b.pos)

theorem velocity_bound (hσ : |σ| = 1) (ha : a ∈ Icc (-b.M) b.M)
    (hd : d ∈ Icc 0 b.M) (he : e ∈ Icc b.β b.M) :
    σ*(a*v+d*l+e*r) ≤ cap b σ v l r := by
  have bound (f K z : ℝ) (hf : |f| ≤ K) : σ*(f*z) ≤ K*|z| := by
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  have h₁ := bound a b.M v (abs_le.mpr ha)
  have h₂ := bound (d-half b) (half b) l (abs_le.mpr
    ⟨by unfold half; linarith [hd.1],by unfold half; linarith [hd.2]⟩)
  have h₃ := bound (e-mid b) (rad b) r (abs_le.mpr
    ⟨by unfold mid rad; linarith [he.1],by unfold mid rad; linarith [he.2]⟩)
  unfold cap center width
  linarith

def unit (v : ℝ) := v/|v|

theorem abs_unit (v : ℝ) : |unit v| ≤ 1 := by
  rw [unit,abs_div,abs_abs]
  exact div_le_one_of_le₀ le_rfl (abs_nonneg v)

theorem unit_mul (v : ℝ) : unit v*v = |v| := by
  by_cases h : v = 0
  · simp [h]
  rw [unit,div_mul_eq_mul_div,← sq,← sq_abs,sq,mul_div_cancel_right₀ _ (abs_ne_zero.mpr h)]

def fraction (b : Bounds) (v l r y : ℝ) :=
  max (-1) (min 1 ((y-center b l r) / width b v l r))

theorem abs_fraction (b : Bounds) (v l r y : ℝ) : |fraction b v l r y| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def diag (b : Bounds) (w v : ℝ) := b.M*(w*unit v)
def back (b : Bounds) (w l : ℝ) := half b + half b*(w*unit l)
def upper (b : Bounds) (w r : ℝ) := mid b + rad b*(w*unit r)

theorem scaled_unit (h : |w| ≤ 1) (v : ℝ) : |w*unit v| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (abs_unit v)

theorem diag_bound (b : Bounds) (h : |w| ≤ 1) (v : ℝ) :
    diag b w v ∈ Icc (-b.M) b.M := by
  apply abs_le.mp
  rw [diag,abs_mul,abs_of_pos b.pos]
  exact mul_le_of_le_one_right b.pos.le (scaled_unit h _)

theorem back_bound (b : Bounds) (h : |w| ≤ 1) (l : ℝ) :
    back b w l ∈ Icc 0 b.M := by
  have hh := abs_le.mp (scaled_unit h l)
  have hl := mul_le_mul_of_nonneg_left hh.1 (half_pos b).le
  have hr := mul_le_mul_of_nonneg_left hh.2 (half_pos b).le
  unfold back half
  unfold half at hl hr
  constructor <;> linarith

theorem upper_bound (b : Bounds) (h : |w| ≤ 1) (r : ℝ) :
    upper b w r ∈ Icc b.β b.M := by
  have hh := abs_le.mp (scaled_unit h r)
  have hl := mul_le_mul_of_nonneg_left hh.1 (rad_nonneg b)
  have hr := mul_le_mul_of_nonneg_left hh.2 (rad_nonneg b)
  unfold upper mid rad
  unfold rad at hl hr
  constructor <;> linarith

theorem select (h : ∀ σ : ℝ, |σ| = 1 → σ*y ≤ cap b σ v l r) :
    let f := fraction b v l r y
    diag b f v*v + back b f l*l + upper b f r*r = y := by
  have h1 := h 1 abs_one
  have h2 := h (-1) (by simp)
  unfold cap at h1 h2
  have hh : |y-center b l r| ≤ width b v l r := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : fraction b v l r y * width b v l r = y-center b l r :=
    normalized_bound hh
  dsimp only
  unfold diag back upper
  unfold center width at he
  linear_combination he + b.M*fraction b v l r y * unit_mul v +
    half b*fraction b v l r y * unit_mul l + rad b*fraction b v l r y * unit_mul r

end Envelope

end CyclicDelay
