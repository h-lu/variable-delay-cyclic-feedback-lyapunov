module

public import Delay.ScalarRoot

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


def seed (u v : Row c → ℂ) (z w : ℂ) := u (first c) + (w-z)*v (first c)

theorem seed_self (u v : Row c → ℂ) (z : ℂ) : seed u v z z = u (first c) := by simp [seed]

theorem seed_deriv (u v : Row c → ℂ) (z : ℂ) :
    HasDerivAt (seed u v z) (v (first c)) z := by
  apply ((((hasDerivAt_id' z).sub_const z).mul_const (v (first c))).const_add
    (u (first c))).congr_deriv
  rw [one_mul]

theorem lift_deriv (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :
    HasDerivAt (fun w => liftRow q η w i) (liftRow q η z i * delay η (sender i)) z := by
  apply (((hasDerivAt_id' z).mul_const (delay η (sender i):ℂ)).cexp.mul_const
    (forward q i:ℂ)⁻¹).congr_deriv
  simp only [liftRow]
  ring

theorem Tangent.next (h : Tangent q η z u v) (hq : ConstantCase b J q) (i : Row c) :
    liftRow q η z i * (((z-q.a i 0)*v i + u i) - (reverse q i:ℂ)*v (previous i)) =
      v (sender i) - (delay η (sender i):ℂ)*u (sender i) := by
  rw [h i,add_sub_cancel_left,← mul_assoc,lift_cancel hq,one_mul]

def PrefixRate (q : Coeff c) (η : Arguments c) (z : ℂ) (u v : Row c → ℂ) (i : Row c) :=
  HasDerivAt (fun w => amp q η w i * seed u v z w) (v i) z

theorem Tangent.advance (h : Tangent q η z u v) (hq : ConstantCase b J q)
    (hk : Kernel q η z u) (hi : PrefixRate q η z u v i)
    (hp : PrefixRate q η z u v (previous i)) :
    HasDerivAt (fun w => advance q η w i * seed u v z w) (v (sender i)) z := by
  have hh := (lift_deriv q η z i).mul ((((hasDerivAt_id' z).sub_const (q.a i 0:ℂ)).mul hi).sub
    (hp.const_mul (reverse q i:ℂ)))
  have he : (fun w => Auto.advance q η w i * seed u v z w) =
      (fun w => liftRow q η w i) * ((fun w : ℂ => w-q.a i 0) *
        (fun w => amp q η w i * seed u v z w) - (fun w => (reverse q i:ℂ) *
          (amp q η w (previous i) * seed u v z w))) := by
    funext w
    simp only [Pi.mul_apply,Pi.sub_apply,advance_val]
    ring
  rw [he]
  apply hh.congr_deriv
  simp only [Pi.mul_apply,Pi.sub_apply,seed_self,hk.canonical hq]
  linear_combination h.next hq i - (delay η (sender i):ℂ) * hk.next hq i

theorem Tangent.prefix_rate (h : Tangent q η z u v) (hq : ConstantCase b J q)
    (hk : Kernel q η z u) (i : Row c) : PrefixRate q η z u v i := by
  induction i using rows with
  | h₀ =>
    simp only [PrefixRate,amp_first,one_mul]
    exact seed_deriv _ _ _
  | h i hi hp he =>
    simp only [PrefixRate,advance_next hi]
    exact h.advance hq hk hp he

theorem Tangent.closure_rate (h : Tangent q η z u v) (hq : ConstantCase b J q)
    (hk : Kernel q η z u) (hn : u ≠ 0) : HasDerivAt (closureEq q η) 0 z := by
  have he := h.advance hq hk (h.prefix_rate hq hk (lastRow c)) (h.prefix_rate hq hk _)
  rw [(successor_last c).1] at he
  have hl := he.sub (seed_deriv u v z)
  rw [sub_self] at hl
  have hd := hl.div (seed_deriv u v z) (by rw [seed_self]; exact hk.first_ne hq hn)
  have hm := hk.close hq (lastRow c)
  rw [(successor_last _).1] at hm
  simp only [Pi.sub_apply,seed_self,hm,sub_self,zero_mul,zero_div] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(seed_deriv u v z).continuousAt.eventually_ne
    (by rw [seed_self]; exact hk.first_ne hq hn)] with w hw
  change Auto.advance q η w (lastRow c) - 1 = (_*_ - _) / _
  rw [eq_div_iff hw,sub_mul,one_mul]

theorem Tangent.chi_rate (h : Tangent q η z u v) (hq : ConstantCase b J q)
    (hk : Kernel q η z u) (hn : u ≠ 0) : HasDerivAt (chi q η) 0 z := by
  have hd : DifferentiableAt ℂ (closing q η) z := by unfold closing;fun_prop
  have he := hd.hasDerivAt.mul (h.closure_rate hq hk hn)
  have hz := (scalar_root hq).mp (characteristic.mpr ⟨u,hn,hk⟩)
  rw [chi_eq hq] at hz
  rw [(mul_eq_zero.mp hz).resolve_left (closing_ne hq _ _),mul_zero,mul_zero,zero_add] at he
  rw [show chi q η = closing q η * closureEq q η from funext (chi_eq hq η)]
  exact he

end Auto

end CyclicDelay
