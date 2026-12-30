module

public import Delay.TestLimits

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

/-- Choices made before fixing any clock, tolerance or control.
The free lower bound on K will also allow the rank construction. -/
structure Design (c : Cycle) (p : Parameters) where
  P : ℕ
  par : parity c P
  target : p.target ≤ P
  L₀ : ℝ
  delay : 0 < L₀
  cap : HasCap c p P L₀
  B : ℝ
  I : ℝ
  inverse : InverseBound c p P B I
  K : ℝ
  margin : 16*p.bounds.M*I ≤ K

variable {p : Parameters} {η : Arguments c} {q : Coeff c} {x : Curve c}
  {a t : ℝ} {k : ℕ}

namespace Design

theorem make (c : Cycle) (p : Parameters) (extra : ℕ → ℝ) :
    ∃ w : Design c p, extra w.P ≤ w.K := by
  obtain ⟨P,hP,ht,L,hL,hc⟩ := has_cap c p
  obtain ⟨B,I,hi⟩ := inverse_bound c p P
  let K := max (16*p.bounds.M*I) (extra P)
  exact ⟨⟨P,hP,ht,L,hL,hc,B,I,hi,K,le_max_left _ _⟩,le_max_right _ _⟩

variable (w : Design c p)

def L := w.B + searchTime c w.P
def waitEnd := w.B+5*breadth c
def D := w.L+w.waitEnd+1

theorem Bpos : 0 < w.B := by linarith [w.inverse.wait,c.hr]
theorem Ipos : 0 < w.I := zero_lt_one.trans_le w.inverse.one
theorem Kpos : 0 < w.K :=
  lt_of_lt_of_le (by have := p.bounds.pos; have := w.Ipos; positivity) w.margin
theorem BL : w.B < w.L := lt_add_of_pos_right _ (searchTime_pos _ _)
theorem Lpos : 0 < w.L := w.Bpos.trans w.BL
theorem wait_pos : 0 < w.waitEnd := by unfold waitEnd; linarith [w.Bpos,breadth_pos c]
theorem Dpos : 0 < w.D := by unfold D; linarith [w.Lpos,w.wait_pos]
theorem Kbig : 4*w.I < w.K := by
  have hh := mul_le_mul_of_nonneg_right p.bounds.hM w.Ipos.le
  linarith [w.margin,w.Ipos]

def Wide (η : Arguments c) (ρ : ℝ) (k : ℕ) (t : ℝ) (φ : History c) :=
  Test η w.K ρ k t φ

def Tight (η : Arguments c) (δ : ℝ) (k : ℕ) (t : ℝ) (φ : History c) :=
  Test η (w.K/2) δ k t φ

def Strict (η : Arguments c) (ρ : ℝ) (k : ℕ) (t : ℝ) (φ : History c) :=
  w.Tight η (ρ/2) k t φ

theorem strict_wide {ρ : ℝ} {φ : History c} (hρ : 0 < ρ) (h : w.Strict η ρ k t φ) :
    w.Wide η ρ k t φ :=
  Test.relax h (half_pos w.Kpos) (half_le_self w.Kpos.le) (half_le_self hρ.le)

theorem tight_wide {ρ δ : ℝ} {φ : History c} (hd : δ ≤ ρ) (h : w.Tight η δ k t φ) :
    w.Wide η ρ k t φ :=
  Test.relax h (half_pos w.Kpos) (half_le_self w.Kpos.le) hd

/-- The exact limiting start gives strict extra room for both tests. -/
theorem slack (hr : Regular p η) (hx : ExactOn η q p.bounds x a t)
    (hk : count (atTime η x a) ≤ (w.P:ℕ∞)) (ht : a+w.B ≤ t)
    (hne : segment x t ≠ 0) (hc : count (atTime η x t) ≤ (k:ℕ∞)) :
    Test η (w.K/4) 0 k t (segment x t) := by
  have hp := norm_pos_iff.mpr hne
  have hwh := w.Kpos
  refine ⟨(visible_segment _ _ _ _).mpr ?_,?_,(untrimmed_eq _ _ _).trans_le hc⟩
  · by_contra hn
    have hh := w.inverse.history hr hx hk ht (not_reaches hn)
      (right_mem_Icc.mpr (sub_le_self t c.hr.le))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < w.K/4)] at hh
    nlinarith [mul_lt_mul_of_pos_right w.Kbig hp]
  · have hl := w.inverse.lip hr hx hk ht (activeBound_history η x t)
    intro u v
    rw [add_zero,mul_right_comm]
    refine (hl u v).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      linarith [w.margin,mul_pos p.bounds.pos w.Ipos]) hp.le

end Design

end CyclicDelay
