module

public import Delay.RunEstimate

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
variable {H B K D ε L : ℝ}

theorem proj_pow (hr : 0 < r) (n : ℕ) (s : ℝ) (φ : History c) :
    f.P r s ((f.A s^n) φ) = (f.A s^n) (f.P r s φ) := by
  rw [f.iterate,f.iterate]
  have ht : s ≤ s+n*f.T := le_add_of_nonneg_right (mul_nonneg (by positivity) f.Tpos.le)
  rw [← f.transport hr ht,(f.perP r).nat_mul n s]

theorem ratio (hr : 0 < r) :
    ∃ w ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) s x, ‖(f.A s^n) (x-f.P r s x)‖*‖f.P r s x‖ ≤
        C*w^n*‖x-f.P r s x‖*‖(f.A s^n) (f.P r s x)‖ := by
  obtain ⟨a,ha,C,hC,h⟩ := f.upper hr
  obtain ⟨b,hb,hb'⟩ := exists_between ha.2
  have hp := ha.1.trans hb
  obtain ⟨D,hD,k⟩ := f.lower hr (b := b) ⟨hp,hb'⟩
  have hC' := one_pos.trans_le hC
  have hD' := one_pos.trans_le hD
  have hA := ha.1
  refine ⟨a/b,⟨div_pos ha.1 hp,(div_lt_one hp).mpr hb⟩,C*D,mul_pos hC' hD',fun n s x => ?_⟩
  have hl := h n s _ (f.rest hr s x)
  have hh := k n s _ (f.idem hr s x)
  apply le_trans (mul_le_mul hl ((le_div_iff₀' (pow_pos hp n)).mpr hh) (norm_nonneg _)
    (by positivity))
  rw [div_pow]
  exact le_of_eq (by ring)

theorem dominated (hr : 0 < r) (hB : 0 < B) :
    ∃ w ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) s x, ‖x‖ ≤ B*‖f.P r s x‖ →
      ‖(f.A s^n) x - f.P r s ((f.A s^n) x)‖ ≤ C*w^n*‖f.P r s ((f.A s^n) x)‖ := by
  obtain ⟨w,hw,C,hC,h⟩ := f.ratio hr
  have hw' := hw.1
  refine ⟨w,hw,C*(B+1),by positivity,fun n s x hx => ?_⟩
  rw [f.proj_pow hr,← map_sub]
  by_cases hz : f.P r s x = 0
  · rw [hz,norm_zero,mul_zero] at hx
    simp [norm_le_zero_iff.mp hx]
  have hh : ‖x-f.P r s x‖ ≤ (B+1)*‖f.P r s x‖ := by
    rw [add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add hx le_rfl)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  apply (h n s x).trans
  calc
    _ ≤ C*w^n*((B+1)*‖f.P r s x‖)*‖(f.A s^n) (f.P r s x)‖ := by gcongr
    _ = _ := by ring

theorem close_n (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s x, ‖x‖ ≤ B*‖f.P r s x‖ →
      ‖f.U (s+n*f.T) s x - f.P r (s+n*f.T) (f.U (s+n*f.T) s x)‖ ≤
      ε*‖f.P r (s+n*f.T) (f.U (s+n*f.T) s x)‖ := by
  obtain ⟨w,hw,C,_,h⟩ := f.dominated hr hB
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hw.1.le hw.2).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro s x hx
  rw [← f.iterate,(f.perP r).nat_mul n s]
  exact (h n s x hx).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))

theorem divide_period (ht : s ≤ t) :
    ∃ n : ℕ, s+n*f.T ≤ t ∧ t-(s+n*f.T) ≤ f.T := by
  let n := ⌊(t-s)/f.T⌋₊
  have hn : (n:ℝ)*f.T ≤ t-s :=
    (le_div_iff₀ f.Tpos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) f.Tpos.le))
  have hh : t-s < ((n:ℝ)+1)*f.T :=
    (div_lt_iff₀ f.Tpos).mp (Nat.lt_floor_add_one _)
  exact ⟨n,by linarith,by linarith⟩

theorem exact_ratio (hr : 0 < r) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s t, s ≤ t → ∀ φ, ‖φ‖ ≤ B*‖f.P r s φ‖ →
      ‖f.U t s φ‖ ≤ C*‖f.P r t (f.U t s φ)‖ := by
  obtain ⟨w,hw,C,hC,h⟩ := f.dominated hr hB
  obtain ⟨D,hD,hi⟩ := f.bounded_inverse hr f.T
  have hw' := f.Wpos f.T
  refine ⟨f.W f.T*(C+1)*D+1,le_add_of_nonneg_left (by positivity),
    fun s t ht φ hx => ?_⟩
  obtain ⟨n,hn,hn'⟩ := f.divide_period ht
  let u := s+n*f.T
  have hs : s ≤ u := le_add_of_nonneg_right (mul_nonneg (by positivity) f.Tpos.le)
  let x := f.U u s φ
  have hh : ‖x-f.P r u x‖ ≤ C*‖f.P r u x‖ := by
    unfold x u
    rw [← f.iterate,(f.perP r).nat_mul n s]
    exact (h n s φ hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC.le (pow_le_one₀ hw.1.le hw.2.le)) (norm_nonneg _))
  have hg : ‖x‖ ≤ (C+1)*‖f.P r u x‖ := by
    rw [add_mul,one_mul]
    exact (norm_le_norm_sub_add x _).trans (add_le_add hh le_rfl)
  rw [← f.rep.compose hs hn,f.transport hr hn]
  have hv := hi _ _ hn hn' _ (f.idem hr u x)
  apply (f.bound hn hn' x).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hv
    (by positivity))) hw'.le

end Floquet


end CyclicDelay
