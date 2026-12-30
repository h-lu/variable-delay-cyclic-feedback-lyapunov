module

public import Delay.VanishingGains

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


variable {A B D E : Row c → ℂ}

def before (D : Row c → ℂ) (i : Row c) := ∏ j ∈ Finset.Iio i, D j

theorem before_first (D : Row c → ℂ) : before D (first c) = 1 := by
  have he : Finset.Iio (first c) = ∅ := by
    ext i; simp [not_lt_of_ge (first_le i)]
  simp [before,he]

theorem sender_prod (D : Row c → ℂ) (hi : i ≠ lastRow c) :
    before D (sender i) = D i * before D i := by
  have he : Finset.Iio (sender i) = insert i (Finset.Iio i) := by
    rw [Finset.insert_Iio]
    ext j
    simp only [Finset.mem_Iio,Finset.mem_Iic,Fin.lt_def,Fin.le_def,(successor_nonlast i hi).1]
    omega
  rw [before,he,Finset.prod_insert (by simp)]
  rfl

theorem through_prod (D : Row c → ℂ) :
    ∏ i, D i = D (lastRow c) * before D (lastRow c) := by
  have he : (Finset.univ : Finset (Row c)) = insert (lastRow c) (Finset.Iio (lastRow c)) := by
    rw [Finset.insert_Iio]; ext i;simp [le_last]
  rw [he,Finset.prod_insert (by simp)];rfl

theorem receiver_prod (D : Row c → ℂ) (hi : i.val ≠ 0) :
    before D i = D (previous i) * before D (previous i) := by
  have he : i ≠ first c := fun h => hi (congrArg Fin.val h)
  have hh := sender_prod D (receiver_not_last he)
  rwa [sender_receiver,receiver,ite_eq_right hi] at hh

theorem scale_prefix {F : Row c → ℂ} (hA : ∀ i, E i = D i * A i)
    (hB : ∀ i, F i = D i * D (previous i) * B i) (hb : B (first c) = 0)
    (hi : conti E F i = before D i * conti A B i)
    (hp : conti E F (previous i) = before D (previous i) * conti A B (previous i)) :
    stepC E F i = D i * before D i * stepC A B i := by
  rw [stepC,hi,hp,hA,hB,stepC]
  by_cases h : i.val = 0
  · rw [show i = first c from Fin.ext h,hb];ring
  rw [receiver_prod D h]
  ring

theorem scaled_conti {F : Row c → ℂ} (hA : ∀ i, E i = D i * A i)
    (hB : ∀ i, F i = D i * D (previous i) * B i) (hb : B (first c) = 0) (i : Row c) :
    conti E F i = before D i * conti A B i := by
  induction i using rows with
  | h₀ => rw [before_first,one_mul,conti_first,conti_first]
  | h i hi hh hp =>
    rw [conti_next _ _ hi,conti_next _ _ hi,sender_prod _ hi]
    exact scale_prefix hA hB hb hh hp

theorem scaled_finish {F : Row c → ℂ} (hA : ∀ i, E i = D i * A i)
    (hB : ∀ i, F i = D i * D (previous i) * B i) (hb : B (first c) = 0) :
    finish E F = (∏ i, D i) * finish A B := by
  rw [through_prod]
  exact scale_prefix hA hB hb (scaled_conti hA hB hb _) (scaled_conti hA hB hb _)

theorem conti_prod (A : Row c → ℂ) (i : Row c) : conti A 0 i = before A i := by
  induction i using row_induction with
  | h₀ => rw [conti_first,before_first]
  | h i hi hp => rw [conti_next _ _ hi,sender_prod _ hi,stepC,hp];simp

theorem finish_prod (A : Row c → ℂ) : finish A 0 = ∏ i, A i := by
  rw [finish,stepC,conti_prod,through_prod];simp

end Auto

end CyclicDelay
