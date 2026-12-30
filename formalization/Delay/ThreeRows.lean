module

public import Delay.HighNarrow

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
variable {Q : ℕ → Coeff c} {Z W : ℕ → ℂ}
variable {j : Row c}

theorem alone_delay (hd : delay η j = totalDelay η) (hi : i ≠ j) : delay η i = 0 := by
  have hh := Finset.add_sum_erase (Finset.univ : Finset (Row c)) (delay η) (Finset.mem_univ j)
  change delay η j + _ = totalDelay η at hh
  have he := Finset.single_le_sum (f := delay η)
    (fun i _ => (lag_range η i 0).1) (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
  exact le_antisymm (by linarith) (lag_range _ _ _).1

theorem three_index (hm : c.m = 3) :
    first c ≠ lastRow c ∧ second c ≠ lastRow c ∧ sender (second c) = lastRow c ∧
    ∀ i : Row c, i = first c ∨ i = second c ∨ i = lastRow c := by
  have hl : (lastRow c).val = 2 := by change c.m-1 = 2;omega
  have he : (first c).val = 0 := rfl
  have hs := second_val c
  have hn : second c ≠ lastRow c := fun h => by rw [h,hl] at hs;contradiction
  refine ⟨fun h => by rw [h,hl] at he;contradiction, hn, Fin.ext ?_, fun i => ?_⟩
  · rw [(successor_nonlast _ hn).1,hs,hl]
  have := i.isLt
  simp only [Fin.ext_iff,he,hs,hl]
  omega

theorem three_finish (hm : c.m = 3) (A B : Row c → ℂ) (hb : B (first c) = 0) :
    finish A B = A (first c)*A (second c)*A (lastRow c)
      - B (second c)*A (lastRow c) - B (lastRow c)*A (first c) := by
  obtain ⟨hf,hs,he,_⟩ := three_index hm
  have h₁ : conti A B (second c) = A (first c) := by
    rw [second,conti_next _ _ hf,stepC,conti_first,hb];ring
  rw [finish,stepC,← he,conti_next _ _ hs,prev_sender hs,h₁,stepC,h₁,
    show previous (second c) = first c from prev_sender hf,conti_first]
  ring

structure Cubic (η : Arguments c) (j : Row c) : Prop where
  dim : c.m = 3
  sign : c.δ = -1
  index : j = second c ∨ j = lastRow c
  lag : delay η j = totalDelay η

theorem FullThree.cubic (h : FullThree η J) : ∃ j, Cubic η j := by
  obtain ⟨hm,hd,i,⟨hi,_⟩,hh⟩ := h
  exact ⟨i,hm,hd,((three_index hm).2.2.2 i).resolve_left
    (fun he => hi (congrArg Fin.val he)),hh⟩

def outside (j : Row c) := if j = second c then lastRow c else first c

def deleted (q : Coeff c) (j : Row c) (i : Row c) : ℂ :=
  if i = j then 0 else (linkGain q i:ℂ)

def cubicPoly (q : Coeff c) (j : Row c) (z : ℂ) :=
  finish (mainDiag q z) (deleted q j)

def constantTerm (q : Coeff c) (j : Row c) :=
  sizeB q + linkGain q j * q.a (outside j) 0

def affine (q : Coeff c) (j : Row c) (z : ℂ) :=
  (linkGain q j:ℂ) * z - constantTerm q j

theorem deleted_first (q : Coeff c) (j : Row c) : deleted q j (first c) = 0 := by
  simp [deleted,gain_zero]

theorem minor_other (hd : delay η j = totalDelay η) (hi : i ≠ j)
    (q : Coeff c) (z : ℂ) : minorDiag q η z i = (linkGain q i:ℂ) := by
  simp [minorDiag,alone_delay hd hi]

theorem Cubic.chi_val (h : Cubic η j) (q : Coeff c) (z : ℂ) :
    chi q η z = cubicPoly q j z - affine q j z * Complex.exp (-z * totalDelay η) := by
  rw [chi,three_finish h.dim _ _ (minor_zero _ _ _),cubicPoly,
    three_finish h.dim _ _ (deleted_first _ _),closing,fullGain,h.sign,
    affine,constantTerm]
  have hs := (three_index h.dim).2.1
  rcases h.index with h'|h' <;> subst j
  · rw [minor_other h.lag hs.symm,minorDiag,h.lag]
    simp only [deleted,ite_true,ite_eq_right hs.symm,outside,mainDiag,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
    ring
  rw [minor_other h.lag hs,minorDiag,h.lag]
  simp only [deleted,ite_true,ite_eq_right hs,ite_eq_right hs.symm,outside,mainDiag,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem Cubic.root (h : Cubic η j) (hq : ConstantCase b J q) (hz : Characteristic q η z) :
    cubicPoly q j z = affine q j z * Complex.exp (-z*totalDelay η) := by
  have he := (scalar_root hq).mp hz
  rw [h.chi_val,sub_eq_zero] at he;exact he

end Auto

end CyclicDelay
