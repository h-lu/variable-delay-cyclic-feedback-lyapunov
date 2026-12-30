module

public import Delay.Stationary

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


def Tube (r δ : ℝ) (φ : History c) :=
  ∀ t : ℝ, 0 ≤ t →
    ‖f.evalTime t φ - f.cutAt r (f.evalTime t φ)‖ ≤
      δ*(1+Real.exp (-t))*‖f.cutAt r (f.evalTime t φ)‖

namespace Tube
variable {f}

theorem bound (h : f.Tube r δ φ) :
    ‖φ‖ ≤ (2*δ+1)*‖f.cutAt r φ‖ := by
  have he := h 0 le_rfl
  rw [f.eval_zero,neg_zero,Real.exp_zero,show (1:ℝ)+1 = 2 by norm_num,mul_comm δ] at he
  rw [add_mul,one_mul]
  exact (norm_le_norm_sub_add φ _).trans (add_le_add he le_rfl)

theorem scale (h : f.Tube r δ φ) (a : ℝ) : f.Tube r δ (a • φ) := by
  intro t ht
  rw [map_smul,map_smul,← smul_sub,norm_smul,norm_smul,mul_left_comm _ ‖a‖]
  exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

theorem closed (f : Floquet c) (r δ : ℝ) : IsClosed {φ | f.Tube r δ φ} := by
  simp only [Tube,ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le ((f.evalTime t).continuous.sub ((f.cutAt r).continuous.comp
      (f.evalTime t).continuous)).norm (continuous_const.mul
        ((f.cutAt r).continuous.comp (f.evalTime t).continuous).norm)

theorem shift (h : f.Tube r δ φ) (hs : f.Stationary) (hd : 0 < δ) (ht : 0 ≤ t) :
    f.Tube r δ (f.evalTime t φ) := by
  intro u hu
  rw [hs.add ht hu]
  refine (h _ (add_nonneg ht hu)).trans ?_
  have he := Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left ht : u ≤ t+u))
  gcongr

end Tube

theorem close_late (h : f.Stationary) (hr : 0 < r) (hb : 0 < B) (hd : 0 < δ) :
    ∃ m : ℕ, ∀ t : ℝ, m*f.T ≤ t → ∀ φ, ‖φ‖ ≤ B*‖f.cutAt r φ‖ →
      ‖f.evalTime t φ - f.cutAt r (f.evalTime t φ)‖ ≤ δ*‖f.cutAt r (f.evalTime t φ)‖ := by
  obtain ⟨D,hD,hi⟩ := f.bounded_inverse hr f.T
  have hw := f.Wpos f.T
  let ε := δ / (f.W f.T * D)
  have he : 0 < ε := div_pos hd (mul_pos hw hD)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (f.close_n hr hb he)
  refine ⟨m+1,fun t ht φ hφ => ?_⟩
  obtain ⟨n,hn,hn'⟩ := f.divide_period ((f.stage_pos (m+1)).trans ht)
  have hmn : m ≤ n := by
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    exact_mod_cast (le_of_mul_le_mul_right (show (m:ℝ)*f.T ≤ n*f.T by linarith) f.Tpos)
  have h₁ := hm n hmn 0 φ hφ
  rw [zero_add] at hn hn' h₁
  have h₂ := hi _ _ hn hn' _ (f.idem hr _ (f.evalTime (n*f.T) φ))
  rw [← f.transport hr hn,f.rep.compose (f.stage_pos n) hn] at h₂
  have h₃ := f.bound hn hn' (f.evalTime (n*f.T) φ - f.P r (n*f.T) (f.evalTime (n*f.T) φ))
  rw [map_sub,← f.transport hr hn,f.rep.compose (f.stage_pos n) hn] at h₃
  rw [← h.cut r t]
  apply h₃.trans
  calc
    _ ≤ f.W f.T * (ε*(D*‖f.P r t (f.evalTime t φ)‖)) :=
      mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ he.le)) hw.le
    _ = _ := by unfold ε; field_simp

end Floquet

end CyclicDelay
