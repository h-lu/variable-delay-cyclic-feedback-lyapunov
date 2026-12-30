module

public import Delay.ScaleRows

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


def mainDiag (q : Coeff c) (z : ℂ) (i : Row c) := z-q.a i 0
def linkGain (q : Coeff c) (i : Row c) := q.b (previous i) 0 * reverse q i
def minorDiag (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :=
  (linkGain q i:ℂ) * Complex.exp (-z*delay η i)

def sizeB (q : Coeff c) := ∏ i, q.b i 0
def fullGain (q : Coeff c) := c.δ * sizeB q
def closing (q : Coeff c) (η : Arguments c) (z : ℂ) :=
  (fullGain q:ℂ)*Complex.exp (-z*totalDelay η)

def chi (q : Coeff c) (η : Arguments c) (z : ℂ) :=
  finish (mainDiag q z) (minorDiag q η z) - closing q η z

def edge (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :=
  (forward q i:ℂ)*Complex.exp (-z * delay η (sender i))

theorem gain_zero (q : Coeff c) : linkGain q (first c) = 0 := by rw [linkGain,zero_reverse,mul_zero]

theorem minor_zero (q : Coeff c) (η : Arguments c) (z : ℂ) :
    minorDiag q η z (first c) = 0 := by simp [minorDiag,gain_zero]

theorem signs (c : Cycle) : ∏ i : Row c, rowSign i = c.δ := by
  have he (i : Row c) : rowSign i = if i = lastRow c then c.δ else 1 := by
    split
    next h => rw [h,(successor_last c).2]
    next h => exact (successor_nonlast i h).2
  simp only [he]
  rw [Finset.prod_ite_eq' _ _ (fun _ => c.δ),ite_eq_left (Finset.mem_univ _)]

theorem prod_edge (q : Coeff c) (η : Arguments c) (z : ℂ) :
    ∏ i, edge q η z i = closing q η z := by
  let e : Row c ≃ Row c := ⟨sender,receiver,receiver_sender,sender_receiver⟩
  have he : ∑ i, (delay η (sender i):ℂ) = (totalDelay η:ℂ) := by
    rw [← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (e.sum_comp (delay η))
  simp only [edge,Finset.prod_mul_distrib,← Complex.exp_sum,← Finset.mul_sum,he,
    ← Complex.ofReal_prod,forward,signs,closing,sizeB,fullGain]

theorem edge_ne (h : ConstantCase b J q) (η : Arguments c) (z : ℂ) (i : Row c) :
    edge q η z i ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (forward_ne h i)) (Complex.exp_ne_zero _)

theorem closing_ne (h : ConstantCase b J q) (η : Arguments c) (z : ℂ) :
    closing q η z ≠ 0 := by
  rw [← prod_edge]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => edge_ne h _ _ _

theorem minor_reverse (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :
    minorDiag q η z i = edge q η z (previous i) * reverse q i := by
  by_cases hi : i.val = 0
  · rw [show i = first c from Fin.ext hi,minor_zero,zero_reverse];simp
  have he : previous i = receiver i := by rw [receiver,ite_eq_right hi]
  have hn := receiver_not_last (show i ≠ first c from fun hh => hi (congrArg Fin.val hh))
  rw [minorDiag,linkGain,edge,forward,he,(successor_nonlast _ hn).2,one_mul,
    sender_receiver,Complex.ofReal_mul]
  ring

theorem chi_eq (h : ConstantCase b J q) (η : Arguments c) (z : ℂ) :
    chi q η z = closing q η z * closureEq q η z := by
  have h₁ (i) : mainDiag q z i = edge q η z i * liftedA q η z i := by
    rw [liftedA,← mul_assoc,mul_comm (edge _ _ _ _),show liftRow _ _ _ _ * edge _ _ _ _ = 1
      from lift_cancel h η z i,one_mul];rfl
  have h₂ (i) : minorDiag q η z i =
      edge q η z i * edge q η z (previous i) * liftedB q η z i := by
    rw [minor_reverse,liftedB]
    have he : liftRow q η z i * edge q η z i = 1 := lift_cancel h η z i
    linear_combination -edge q η z (previous i) * (reverse q i:ℂ) * he
  rw [chi,closureEq,scaled_finish h₁ h₂ (by simp [liftedB,zero_reverse]),prod_edge,mul_sub,mul_one]

end Auto

end CyclicDelay
