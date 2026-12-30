module

public import Delay.TailRates
public import Delay.Splitting

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}
variable {δ ε B D : ℝ} {n j : ℕ} {x : Curve c}


/-- Consequences at phase zero of the finite family given by C. -/
structure InitialRanks (rate : ℝ) where
  P : ℕ
  par : parity c P
  E : Planes c
  F : Planes c
  linked : ∀ n, Level c P n → ∃ r, Linked f.baseM (E n 0) (F n 0) n r
  see : ∀ n, Level c P n → ∀ x ∈ CyclicDelay.block E F n 0, x ≠ 0 → ¬ Adjacent f.η 0 x
  speed : ∃ C, ∀ y ∈ F P 0, ∀ n : ℕ,
    ‖(f.A 0^n) y‖ ≤ Real.exp (-(rate+1)*f.T)^n*C*‖y‖

theorem shift_lead (hs : f.Stationary) {V : Index c} (hv : Static V) {E F : Planes c}
    (hi : ∀ s, Intrinsic (Solves (rhs f.q f.η)) f.U V n s (E n s) (F n s))
    (t : ℝ) : E n t ≤ E n 0 := by
  intro φ hφ
  obtain ⟨x,hx,he,h'⟩ := (hi t).1 φ |>.mp hφ
  apply ((hi 0).1 _).mpr
  refine ⟨shiftCurve x t,fun a b hab =>
    f.laws.shift (hs t).law (hx _ _ (add_le_add_left hab t)),?_,?_⟩
  · rw [segment_shift,zero_add,he]
  intro v
  rw [Inside,segment_shift,hv v (v+t)]
  exact h' _

theorem exp_steps (d T : ℝ) (n : ℕ) :
    Real.exp (d*(0+n*T-0)) = Real.exp (d*T)^n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem anchor (hs : f.Stationary) {V : Index c} (hv : Static V)
    {E F : Planes c} {α L : ℝ} (ha : 0 < α) (hl : 0 < L)
    (hd : Dim (E n 0) (n+1)) (hh : IsCompl (E n 0) (F n 0))
    (hi : ∀ s, Intrinsic (Solves (rhs f.q f.η)) f.U V n s (E n s) (F n s))
    (ht : ∀ t ≥ 0, Transport f.U E F n 0 t L α) :
    ∃ r, Linked f.baseM (E n 0) (F n 0) n r := by
  have hw : Real.exp (-α*f.T) ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) f.Tpos)⟩
  have ht' := ht (0+f.T) (le_add_of_nonneg_right f.Tpos.le)
  apply linked_exists (f.extM 0) (f.power 0) hd hh _
    (fun x hx hn => (ht'.2.2 x hx hn).1) hw hl
  · intro x hx hn y hy k
    rw [f.iterate,f.iterate]
    obtain ⟨hne,hb⟩ := (ht (0+k*f.T) (le_add_of_nonneg_right (f.stage_pos _))).2.2 x hx hn
    have h' := hb y hy
    rw [exp_steps] at h'
    exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mp h'
  intro x hx
  apply f.shift_lead hs hv hi (0+f.T)
  change f.U (0+f.T) 0 x ∈ (E n (0+f.T) : Set (History c))
  rw [← show (f.U (0+f.T) 0) '' (E n 0 : Set (History c)) =
    (E n (0+f.T) : Set (History c)) from ht'.1]
  exact mem_image_of_mem _ hx

end Floquet

end CyclicDelay
