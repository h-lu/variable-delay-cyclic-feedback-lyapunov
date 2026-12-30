module

public import Delay.SafeSlope

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}


open Asymptotic

theorem Tangent.reflect (h : Tangent q η z u v) :
    Tangent q η (conj z) (fun i => conj (u i)) (fun i => conj (v i)) := by
  intro i
  simpa only [map_sub,map_add,map_mul,map_neg,Complex.conj_ofReal,← Complex.exp_conj] using
    congrArg (starRingEnd ℂ) (h i)

theorem Visible.reflect (h : Visible q η z u) :
    Visible q η (conj z) (fun i => conj (u i)) := by
  intro i
  obtain ⟨hu,r,hr,he⟩ := h i
  refine ⟨by simpa,conj r,by simpa,?_⟩
  simpa only [map_mul,map_neg,Complex.conj_ofReal,← Complex.exp_conj] using
    congrArg (starRingEnd ℂ) he

theorem conj_vector_ne (hu : u ≠ 0) : (fun i => conj (u i)) ≠ 0 := by
  intro he
  apply hu
  funext i
  have hh := congrFun he i
  simpa using hh

theorem SimplePair.reflect (h : SimplePair q η z) : SimplePair q η (conj z) := by
  refine ⟨by simpa using h.nonreal,?_,?_,?_⟩
  · intro w hw he
    simpa using (h.alone w hw he).symm
  · intro u v hk hu ht
    have he := hk.reflect
    have hh := ht.reflect
    rw [starRingEnd_self_apply] at he hh
    exact h.simple _ _ he (conj_vector_ne hu) hh
  intro u hk hu
  have he := hk.reflect
  rw [starRingEnd_self_apply] at he
  simpa only [starRingEnd_self_apply] using (h.observe _ he (conj_vector_ne hu)).reflect

theorem chi_entire (h : ConstantCase b J q) (η : Arguments c) : Differentiable ℂ (chi q η) := by
  rw [show chi q η = fun z => closing q η z * closureEq q η z from funext (chi_eq h η)]
  exact Differentiable.mul (by unfold closing;fun_prop) (closure_form _ _).entire

def nearRoot (q : Coeff c) (η : Arguments c) (z w : ℂ) := chi q η (z+w) / z^c.m

theorem near_entire (h : ConstantCase b J q) (η : Arguments c) (z : ℂ) :
    Differentiable ℂ (nearRoot q η z) :=
  ((chi_entire h η).comp ((differentiable_const z).add differentiable_id)).div_const _

theorem Tangent.near_zero (h : Tangent q η z u v) (hq : ConstantCase b J q)
    (hk : Kernel q η z u) (hn : u ≠ 0) : deriv (nearRoot q η z) 0 = 0 := by
  have he := (h.chi_rate hq hk hn)
  have hg : HasDerivAt (chi q η) 0 (z+0) := by simpa
  apply HasDerivAt.deriv
  apply ((hg.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add z)).div_const (z^c.m)).congr_deriv
  simp

structure Deep (η : Arguments c) (Q : ℕ → Coeff c) (Z : ℕ → ℂ) : Prop where
  far : Tendsto (fun n => (Z n).re) along atBot
  upper : ∀ᶠ n in along, 0 ≤ (Z n).im
  root : ∀ᶠ n in along, Characteristic (Q n) η (Z n)

variable {Q : ℕ → Coeff c} {Z W : ℕ → ℂ}

def Seen (q : Coeff c) (η : Arguments c) (z : ℂ) :=
  ∀ u, Kernel q η z u → u ≠ 0 → Visible q η z u

structure HighLaw (η : Arguments c) (Q : ℕ → Coeff c) (Z : ℕ → ℂ) : Prop where
  nonreal : ∀ᶠ n in along, 0 < (Z n).im
  visible : ∀ᶠ n in along, Seen (Q n) η (Z n)
  localEq : Vary (fun n => nearRoot (Q n) η (Z n)) (localLimit (totalDelay η))
  close : ∀ W, Deep η Q W → (∀ᶠ n in along, (W n).re = (Z n).re) →
    Tendsto (fun n => W n-Z n) along (𝓝 0)

theorem total_pos (hp : ∃ j, 0 < lag η j 0) : 0 < totalDelay η := by
  obtain ⟨i,hi⟩ := hp
  exact hi.trans_le (Finset.single_le_sum (f := fun i => lag η i 0)
    (fun i _ => (lag_range _ _ _).1) (Finset.mem_univ i))

end Auto

end CyclicDelay
