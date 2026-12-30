module

public import Delay.ScalarRoot
public import Delay.RegularZeros

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {b : Bounds} {η : Arguments c} {J : Set (Link c)}
  {j : Link c} {z w : ℂ} {K d B τ p ε : ℝ}

/-- A tridiagonal determinant with one active minor has one quadratic factor. -/
def blockTerm (j : Link c) (x y g k : ℂ) (n : ℕ) : ℂ :=
  if n < j.val.val then g^n else
  if n = j.val.val then x*g^(n-1) else (x*y-k)*g^(n-2)

theorem block_step {A M : Row c → ℂ} {x y g k : ℂ}
    (hx : A (previous j.val) = x) (hy : A j.val = y)
    (hg : ∀ i, i ≠ previous j.val → i ≠ j.val → A i = g)
    (hk : M j.val = k) (hM : ∀ i, i ≠ j.val → M i = 0)
    (i : Row c)
    (hi : conti A M i = blockTerm j x y g k i.val)
    (hp : conti A M (previous i) = blockTerm j x y g k (previous i).val) :
    stepC A M i = blockTerm j x y g k (i.val+1) := by
  have hj := j.property
  rw [stepC,hi,hp]
  by_cases he : i = j.val
  · subst i
    have hlt : (previous j.val).val < j.val.val := previous_lt hj
    rw [hy,hk,blockTerm,ite_eq_right (lt_irrefl _),ite_eq_left rfl,blockTerm,ite_eq_left hlt,
      blockTerm,ite_eq_right (by omega),ite_eq_right (by omega),show j.val.val+1-2 = j.val.val-1 by omega]
    change y * _ - k*g^(j.val.val-1) = _
    ring
  rw [hM i he,zero_mul,sub_zero]
  have hn : i.val ≠ j.val.val := fun h => he (Fin.ext h)
  by_cases h : i = previous j.val
  · have hv : i.val = j.val.val-1 := congrArg Fin.val h
    rw [show A i = x by rw [h,hx]]
    simp only [blockTerm]
    rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel]
  have hv : i.val ≠ j.val.val-1 := fun hh => h (Fin.ext hh)
  rw [hg i h he]
  unfold blockTerm
  rcases lt_or_gt_of_ne hn with h₁ | h₁
  · rw [ite_eq_left h₁,ite_eq_left (by omega),pow_succ']
  rw [ite_eq_right (by omega),ite_eq_right hn,ite_eq_right (by omega),ite_eq_right (by omega),
    show i.val+1-2 = i.val-2+1 by omega,pow_succ']
  ring

theorem block_finish {A M : Row c → ℂ} {x y g k : ℂ}
    (hx : A (previous j.val) = x) (hy : A j.val = y)
    (hg : ∀ i, i ≠ previous j.val → i ≠ j.val → A i = g)
    (hk : M j.val = k) (hM : ∀ i, i ≠ j.val → M i = 0) :
    finish A M = (x*y-k)*g^(c.m-2) := by
  have ht (i : Row c) : conti A M i = blockTerm j x y g k i.val := by
    induction i using rows with
    | h₀ =>
      rw [conti_first,blockTerm,ite_eq_left (show (first c).val < j.val.val from Nat.pos_of_ne_zero j.property)]
      exact (pow_zero g).symm
    | h i hi hh hp =>
      rw [conti_next _ _ hi,(successor_nonlast i hi).1]
      exact block_step hx hy hg hk hM i hh hp
  have hj := j.val.isLt
  rw [finish,block_step hx hy hg hk hM _ (ht _) (ht _),
    show (lastRow c).val+1 = c.m by change c.m-1+1=c.m; have := c.hm;omega,blockTerm,
    ite_eq_right (by omega),ite_eq_right (by omega)]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smooth_finish {A M : X → Row c → ℂ}
    (ha : ∀ i, ContDiff ℝ 1 (fun u => A u i))
    (hm : ∀ i, ContDiff ℝ 1 (fun u => M u i)) :
    ContDiff ℝ 1 (fun u => finish (A u) (M u)) := by
  have ht (i : Row c) : ContDiff ℝ 1 (fun u => conti (A u) (M u) i) := by
    induction i using rows with
    | h₀ => simp only [conti_first];exact contDiff_const
    | h i hi hh hp =>
      simp only [conti_next _ _ hi,stepC]
      exact ((ha i).mul hh).sub ((hm i).mul hp)
  exact ((ha _).mul (ht _)).sub ((hm _).mul (ht _))

end Auto

end CyclicDelay
