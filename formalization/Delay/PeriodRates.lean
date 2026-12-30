module

public import Delay.GroupMargin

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

theorem switch_pow (ht : s ≤ t) (n : ℕ) (x : History c) :
    f.U t s ((f.A s^n) x) = (f.A t^n) (f.U t s x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (f.A t),mul_apply_eq_comp,mul_apply_eq_comp,f.switch ht,ih]

theorem factor_A (ht : s ∈ Icc 0 f.T) (φ : History c) :
    f.U s 0 (f.U f.T s φ) = f.A s φ := by
  nth_rw 1 [← f.per.operator f.bounded f.rep ht.1]
  rw [zero_add,f.rep.compose ht.2 (le_add_of_nonneg_left ht.1)]

theorem retime (s : ℝ) : ∃ u ∈ Icc 0 f.T, f.A s = f.A u ∧ f.M s = f.M u ∧
    ∀ r, f.P r s = f.P r u := by
  obtain ⟨u,hu,n,rfl⟩ := phase s f.Tpos
  exact ⟨u,hu,f.perA.int_mul n u,f.perM.int_mul n u,fun r => (f.perP r).int_mul n u⟩

theorem lower_return (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc 0 f.T, ∀ x, f.P r s x = x →
      ‖x‖ ≤ C*‖f.U f.T s x‖ := by
  obtain ⟨C,hC,hh⟩ := f.inverse_A hr 0
  refine ⟨f.W f.T*C,mul_pos (f.Wpos _) hC,fun s hs x hx => ?_⟩
  have ht : s ∈ Icc (0:ℝ) (0+f.T) := by simpa using hs
  obtain ⟨y,hy,he,_⟩ := f.factor hr ht x
  rw [hx] at he
  rw [← he,mul_assoc,f.rep.compose hs.1 hs.2]
  apply (f.bound hs.1 (by simpa using hs.2 : s-0 ≤ f.T) _).trans
  have hh' := hh y hy
  unfold A at hh'
  rw [zero_add] at hh'
  exact mul_le_mul_of_nonneg_left hh' (f.Wpos _).le

theorem upper (hr : 0 < r) :
    ∃ a ∈ Ioo 0 r, ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) s x, f.P r s x = 0 →
      ‖(f.A s^n) x‖ ≤ C*a^n*‖x‖ := by
  obtain ⟨a,ha,C,hC,h⟩ := (f.slice hr f.T).slow
  let W := f.W f.T
  have hw : 0 < W := f.Wpos _
  have hp := ha.1
  have hc := zero_le_one.trans hC
  let D := max 1 (W*C*W/a)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨a,ha,D,hD,fun n s x hx => ?_⟩
  obtain ⟨u,hu,hA,_,hP⟩ := f.retime s
  rw [hP] at hx
  rw [hA]
  cases n with
  | zero =>
    simp only [pow_zero,one_apply_eq_self,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg x) hD
  | succ n =>
    rw [pow_succ',mul_apply_eq_comp,← f.factor_A hu,f.switch_pow hu.2]
    have h₁ := h n _ (f.low hr hu.2 hx)
    have h₂ : ‖f.U f.T u x‖ ≤ W*‖x‖ := f.bound hu.2
      (sub_le_self _ hu.1) _
    apply (f.bound hu.1 (by simpa using hu.2 : u-0 ≤ f.T) _).trans
    calc
      _ ≤ W*(C*a^n*(W*‖x‖)) :=
        mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) hw.le
      _ = W*C*W/a*a^(n+1)*‖x‖ := by rw [pow_succ]; field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem lower (hr : 0 < r) (hb : b ∈ Ioo 0 r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) s x, f.P r s x = x →
      b^n*‖x‖ ≤ C*‖(f.A s^n) x‖ := by
  obtain ⟨C,hC,h⟩ := (f.slice hr f.T).fast hb
  obtain ⟨B,hB,hb'⟩ := f.lower_return hr
  have hc := zero_le_one.trans hC
  have hp := hb.1
  refine ⟨max 1 (B*C*f.W f.T),le_max_left _ _,fun n s x hx => ?_⟩
  obtain ⟨u,hu,hA,_,hP⟩ := f.retime s
  rw [hP] at hx
  rw [hA]
  have hh := h n _ (f.high hr hu.2 hx)
  rw [← f.switch_pow hu.2] at hh
  calc
    _ ≤ b^n*(B*‖f.U f.T u x‖) := mul_le_mul_of_nonneg_left
      (hb' u hu x hx) (by positivity)
    _ = B*(b^n*‖f.U f.T u x‖) := by ring
    _ ≤ B*(C*(f.W f.T*‖(f.A u^n) x‖)) := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (f.bound hu.2 (sub_le_self _ hu.1) _) hc)) hB.le
    _ ≤ _ := by rw [← mul_assoc C,← mul_assoc B,← mul_assoc B]; gcongr; exact le_max_right _ _

theorem many_periods (B : ℝ) : ∃ n : ℕ, B < n*f.T := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/f.T)
  exact ⟨n,(div_lt_iff₀ f.Tpos).mp hn⟩

theorem bounded_inverse (hr : 0 < r) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t, s ≤ t → t-s ≤ B → ∀ x, f.P r s x = x →
      ‖x‖ ≤ C*‖f.U t s x‖ := by
  obtain ⟨n,hn⟩ := f.many_periods B
  obtain ⟨C,hC,h⟩ := f.lower hr (b := r/2) ⟨half_pos hr,half_lt_self hr⟩
  have hp := pow_pos (half_pos hr) n
  have hc := one_pos.trans_le hC
  refine ⟨((r/2)^n)⁻¹*(C*f.W (n*f.T)),mul_pos (inv_pos.mpr hp) (mul_pos hc (f.Wpos _)),
    fun s t hs ht x hx => ?_⟩
  rw [mul_assoc,mul_assoc,le_inv_mul_iff₀ hp]
  apply (h n s x hx).trans
  rw [f.iterate,← f.rep.compose hs (by linarith : t ≤ s+n*f.T)]
  exact mul_le_mul_of_nonneg_left (f.bound (by linarith) (by linarith) _) hc.le

end Floquet


end CyclicDelay
