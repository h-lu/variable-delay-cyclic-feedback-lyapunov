module

public import Delay.Continuant

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Polynomial Asymptotics Bornology
variable {g f : ℂ → ℂ} {a b : ℂ} {p q : Polynomial ℂ} {d : ℝ}

namespace SlowLeft

theorem bounded {D : ℝ} (h : ∀ z : ℂ, z.re ≤ 1 → ‖f z‖ ≤ D) : SlowLeft f :=
  ⟨0,max 1 D,lt_max_of_lt_left one_pos,fun z hz => by
    rw [pow_zero,mul_one];exact (h _ hz).trans (le_max_right _ _)⟩

theorem const (a : ℂ) : SlowLeft (fun _ => a) := bounded fun _ _ => le_refl _

theorem variable_form : SlowLeft (fun z => z) :=
  ⟨1,1,one_pos,fun _ _ => by rw [pow_one,one_mul];linarith⟩

theorem exp (hd : 0 ≤ d) : SlowLeft (fun z => Complex.exp (z*d)) := by
  apply bounded (D := Real.exp d)
  intro z hz
  rw [exp_norm,Real.exp_le_exp]
  exact mul_le_of_le_one_left hd hz

theorem mul (h : SlowLeft f) (k : SlowLeft g) : SlowLeft (fun z => f z * g z) := by
  obtain ⟨m,C,hc,h⟩ := h
  obtain ⟨n,D,hd,k⟩ := k
  refine ⟨m+n,C*D,mul_pos hc hd,fun z hz => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (h _ hz) (k _ hz) (norm_nonneg _) (by positivity)

theorem sub (h : SlowLeft f) (k : SlowLeft g) : SlowLeft (fun z => f z - g z) := by
  obtain ⟨m,C,hc,h⟩ := h
  obtain ⟨n,D,hd,k⟩ := k
  refine ⟨m+n,C+D,add_pos hc hd,fun z hz => ?_⟩
  rw [add_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (h _ hz) (k _ hz)).trans ?_)
  have hs : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  gcongr <;> omega

theorem add (h : SlowLeft f) (k : SlowLeft g) : SlowLeft (fun z => f z + g z) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using h.sub ((const (-1)).mul k)

end SlowLeft

variable {A B L : ℂ → Row c → ℂ}

theorem form_finish {A₀ B₀ : Row c → ℂ}
    (hA : ∀ i, ExpForm (fun z => A z i) (A₀ i))
    (hB : ∀ i, ExpForm (fun z => B z i) (B₀ i)) :
    ExpForm (fun z => finish (A z) (B z)) (finish A₀ B₀) := by
  have hh (i : Row c) : ExpForm (fun z => conti (A z) (B z) i) (conti A₀ B₀ i) := by
    induction i using rows with
    | h₀ => simp only [conti_first];exact ExpForm.const _
    | h i hi hp hq =>
      simp only [conti_next _ _ hi,stepC]
      exact ((hA _).mul hp).sub ((hB _).mul hq)
  exact ((hA _).mul (hh _)).sub ((hB _).mul (hh _))

theorem slow_finish (hA : ∀ i, SlowLeft (fun z => A z i))
    (hB : ∀ i, SlowLeft (fun z => B z i))
    (hL : ∀ i, SlowLeft (fun z => L z (sender i) - (A z i * L z i - B z i * L z (previous i)))) :
    ∀ i, SlowLeft (fun z => (finish (A z) (B z)-1)*L z i) := by
  have hg (i : Row c) : SlowLeft (fun z => L z i - conti (A z) (B z) i * L z (first c)) := by
    induction i using rows with
    | h₀ => simp only [conti_first,one_mul,sub_self];exact SlowLeft.const _
    | h i hi hp hq =>
      simp only [conti_next _ _ hi,stepC]
      convert (hL i).add (((hA i).mul hp).sub ((hB i).mul hq)) using 1
      funext z;ring
  have hs : SlowLeft (fun z => (finish (A z) (B z)-1)*L z (first c)) := by
    convert (((hB (lastRow c)).mul (hg (previous (lastRow c)))).sub
      ((hA (lastRow c)).mul (hg (lastRow c)))).sub (hL (lastRow c)) using 1
    funext z
    rw [(successor_last _).1,finish,stepC]
    ring
  intro i
  induction i using rows with
  | h₀ => exact hs
  | h i hi hp hq =>
    have hv : SlowLeft (fun z => finish (A z) (B z)-1) := by
      have hk (i : Row c) : SlowLeft (fun z => conti (A z) (B z) i) := by
        induction i using rows with
        | h₀ => simp only [conti_first];exact SlowLeft.const _
        | h i hi hp hq =>
          simp only [conti_next _ _ hi,stepC]
          exact ((hA _).mul hp).sub ((hB _).mul hq)
      exact (((hA _).mul (hk _)).sub ((hB _).mul (hk _))).sub (SlowLeft.const _)
    convert (hv.mul (hL i)).add (((hA i).mul hp).sub ((hB i).mul hq)) using 1
    funext z;ring

end Auto

end CyclicDelay
