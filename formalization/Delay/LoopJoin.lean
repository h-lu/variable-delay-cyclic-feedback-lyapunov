module

public import Delay.RepeatLoop

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable {f : Floquet c} {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}
variable {V : Index c} {x : Curve c} {d : ℕ} {D : ℝ} {v : History c} {N : ℕ → ℕ}


open Splice

theorem scale_ratio (hr : 1 ≤ ρ) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    1 ≤ |(scaleAt ρ d (-(n:ℤ)))⁻¹ * scaleAt ρ d n| := by
  have hpos := one_pos.trans_le hr
  have ha : -(n:ℤ) ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn.ne')
  rw [abs_mul,abs_inv,one_le_inv_mul₀ (abs_pos.mpr (scale_ne hpos d ha))]
  simp only [scaleAt,abs_mul,abs_pow,Int.cast_neg,abs_neg,abs_inv,
    abs_of_pos hpos,zpow_natCast,zpow_neg]
  exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ hr)).trans
    (one_le_pow₀ hr)) (by positivity)

theorem make_loop (he : f.Returns k s ρ φ x v d N) (hn : φ ≠ 0) (hz : Adjacent f.η s φ)
    {n : ℕ} (hp : 0 < n) (hg : 2*c.r < n*f.T)
    {ε : ℝ} {δ : ℝ}
    (hs : ∀ b : ℝ, f.P 1 b v = v → ∀ x z : Curve c,
      Entire (Solves (rhs f.q f.η)) x → Entire (Solves (rhs f.q f.η)) z →
      ‖segment x b-v‖ < δ → ‖segment z b-segment x b‖ < δ → ∀ a, a ≤ b →
      Approximate (rhs f.q f.η) (blend x z b) a (b+2*c.r) ε)
    (hx : ‖(scaleAt ρ d n)⁻¹ • f.histories s x n - v‖ < δ)
    (hd : ‖(scaleAt ρ d (-(n:ℤ)))⁻¹ • f.histories s x (-(n:ℤ)) -
      (scaleAt ρ d n)⁻¹ • f.histories s x n‖ < δ) :
    Loop (fun y a b => Approximate (rhs f.q f.η) y a b ε) f.η ((↑(2*n):ℝ)*f.T) := by
  let p : ℝ := (↑(2*n):ℝ)*f.T
  let b := s+n*f.T
  let a := b+2*c.r-p
  let A := scaleAt ρ d n
  let B := scaleAt ρ d (-(n:ℤ))
  let X := A⁻¹ • x
  let Z := B⁻¹ • shiftCurve x (-p)
  have ha : A ≠ 0 := scale_ne (one_pos.trans_le he.rad) _ (Int.natCast_ne_zero.mpr hp.ne')
  have hb : s ≤ b := le_add_of_nonneg_right (by have := f.Tpos; positivity)
  have hp' : p = 2*(n:ℝ)*f.T := by simp [p]
  have hu : a+p = b+2*c.r := sub_add_cancel _ _
  have hv : a ≤ s := by unfold a b; rw [hp']; linarith
  have hX : Entire (Solves (rhs f.q f.η)) X :=
    fun _ _ h => (he.entire _ _ h).smul (rhs_linear _ _) _
  have hZ : Entire (Solves (rhs f.q f.η)) Z := by
    intro u w h
    exact (f.laws.shift (f.per.law.nat_mul (2*n)).neg
      (he.entire _ _ (add_le_add_left h (-p)))).smul (rhs_linear _ _) _
  have hP : f.P 1 b v = v := by
    rw [show b = s+n*f.T from rfl,(f.perP 1).nat_mul n s]
    exact (f.slice one_pos s).modulus_high he.rad he.top
  have hX' : segment X b = A⁻¹ • f.histories s x n := by
    simp [X,histories,b,segment_smul]
  have hZ' : segment Z b = B⁻¹ • f.histories s x (-(n:ℤ)) := by
    unfold Z histories
    rw [segment_smul,segment_shift,Int.cast_neg,Int.cast_natCast,
      show b + -p = s + -(n:ℝ)*f.T by unfold b; rw [hp'];ring]
  have hsol := hs b hP X Z hX hZ (by rw [hX'];exact hx)
    (by rw [hZ',hX']; exact hd) a (hv.trans hb)
  refine ⟨blend X Z b,a,B⁻¹*A,scale_ratio he.rad d hp,?_,?_,s,⟨hv,?_⟩,?_,?_⟩
  · change Approximate _ _ _ (a+p) _
    rw [hu]; exact hsol
  · change segment _ (a+p) = _
    rw [after_seg _ _ hu.ge,before_seg _ _ (hv.trans hb)]
    unfold Z X
    rw [segment_smul,segment_shift,add_neg_cancel_right,segment_smul,smul_smul,
      mul_assoc,mul_inv_cancel₀ ha,mul_one]
  · change s ≤ a+p
    rw [hu]; linarith [c.hr]
  · rw [before_seg _ _ hb,show X = A⁻¹ • x from rfl,segment_smul,he.start]
    exact smul_ne_zero (inv_ne_zero ha) hn
  obtain ⟨i,hi⟩ := hz
  refine ⟨i,?_⟩
  rw [before_seg _ _ hb,show X = A⁻¹ • x from rfl,segment_smul,he.start,observe_smul,hi,smul_zero]

end Floquet

end CyclicDelay
