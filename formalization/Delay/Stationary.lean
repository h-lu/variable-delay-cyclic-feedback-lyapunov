module

public import Delay.Individual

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


def Stationary := ∀ a : ℝ, PeriodicData f.q f.η a

abbrev evalTime (t : ℝ) := f.U t 0
abbrev cutAt (r : ℝ) := f.P r 0
abbrev stage (n : ℕ) := f.evalTime (n*f.T)
abbrev baseM := f.M 0

theorem eval_zero (φ : History c) : f.evalTime 0 φ = φ := f.rep.initial _ _

theorem stage_zero (φ : History c) : f.stage 0 φ = φ := by simp [stage,f.eval_zero]
theorem stage_pos (n : ℕ) : 0 ≤ n*f.T := mul_nonneg (by positivity) f.Tpos.le

namespace Stationary
variable {f} (h : f.Stationary)
include h

theorem obs (φ : History c) (i : Row c) (t : ℝ) :
    observe f.η t φ i = observe f.η 0 φ i := by
  simpa using (h t).observe φ i 0

theorem cut (r t : ℝ) : f.P r t = f.cutAt r := by
  simpa using f.symP (h t) r 0

theorem eval (ht : 0 ≤ t) (s : ℝ) : f.U (t+s) s = f.evalTime t := by
  simpa using (h s).operator f.bounded f.rep ht

theorem forward (hx : Solves (rhs f.q f.η) x s t) :
    f.evalTime (t-s) (segment x s) = segment x t := by
  rw [← h.eval (sub_nonneg.mpr hx.1) s,sub_add_cancel,f.rep.2 _ _ _ hx]

theorem through (hx : Solves (rhs f.q f.η) x (s-t) s) :
    f.evalTime t (segment x (s-t)) = segment x s := by
  simpa using h.forward hx

theorem add (hs : 0 ≤ s) (ht : 0 ≤ t) (φ : History c) :
    f.evalTime t (f.evalTime s φ) = f.evalTime (s+t) φ := by
  rw [← h.eval ht s,add_comm t s]
  exact f.rep.compose hs (le_add_of_nonneg_right ht) _

theorem commute (hs : 0 ≤ s) (ht : 0 ≤ t) (φ : History c) :
    f.evalTime t (f.evalTime s φ) = f.evalTime s (f.evalTime t φ) := by
  rw [h.add hs ht,h.add ht hs,add_comm]

theorem suc (n : ℕ) (φ : History c) : f.stage n (f.evalTime f.T φ) = f.stage (n+1) φ := by
  rw [stage,h.add f.Tpos.le (f.stage_pos n),stage,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem proj (hr : 0 < r) (ht : 0 ≤ t) (φ : History c) :
    f.cutAt r (f.evalTime t φ) = f.evalTime t (f.cutAt r φ) := by
  have he := f.transport hr ht φ
  rwa [h.cut r t] at he

theorem nz (hr : 0 < r) (ht : 0 ≤ t) (hn : f.cutAt r φ ≠ 0) :
    f.cutAt r (f.evalTime t φ) ≠ 0 := by
  rw [h.proj hr ht]
  obtain ⟨C,_,hh⟩ := f.bounded_inverse hr t
  have hb := hh 0 t ht (by simp) _ (f.idem hr 0 φ)
  intro he
  apply hn
  rw [show f.U t 0 _ = _ from he,norm_zero,mul_zero] at hb
  exact norm_le_zero_iff.mp hb

end Stationary
end Floquet

end CyclicDelay
