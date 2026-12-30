module

public import Delay.Visits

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

variable {γ : ℝ} {n : ℕ}

theorem integer_anchor (s : ℝ) : ∃ m : ℤ, s ≤ m*f.T ∧ m*f.T ≤ s+f.T := by
  obtain ⟨u,hu,n,he⟩ := phase s f.Tpos
  refine ⟨n+1,?_⟩
  push_cast
  constructor <;> linarith [hu.1,hu.2]

theorem block (m : ℤ) (ha : s ≤ m*f.T) (ht : m*f.T ≤ t)
    (h : f.Bad γ t (f.U t s φ)) :
    ∃ k : ℕ, m*f.T+k*f.T ≤ t ∧ t-(m*f.T+k*f.T) ≤ f.T ∧
      (f.A 0^k) (f.U (m*f.T) s φ) ≠ 0 ∧ f.Weak γ ((f.A 0^k) (f.U (m*f.T) s φ)) := by
  obtain ⟨k,hk,hk'⟩ := f.divide_period ht
  let b := m*f.T+k*f.T
  have hb : m*f.T ≤ b :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) f.Tpos.le)
  have hm : f.A (m*f.T) = f.A 0 := by simpa using f.perA.int_mul m 0
  have he : (f.A 0^k) (f.U (m*f.T) s φ) = f.U b s φ := by
    rw [← hm,f.iterate,f.rep.compose ha hb]
  refine ⟨k,hk,hk',?_⟩
  rw [he]
  have hc : PeriodicData f.q f.η b := by
    have hd := f.per.int_mul (m+k)
    push_cast at hd
    rwa [add_mul] at hd
  have htb : 0 ≤ t-b := sub_nonneg.mpr hk
  have hu : f.U (t-b) 0 (f.U b s φ) = f.U t s φ := by
    rw [← hc.operator f.bounded f.rep htb,sub_add_cancel,zero_add,f.rep.compose (ha.trans hb) hk]
  have hi : f.Bad γ (t-b) (f.U (t-b) 0 (f.U b s φ)) := by
    rw [hu,← f.bad_sym hc,sub_add_cancel]
    exact h
  constructor
  · intro hz
    rw [hz,map_zero] at hi
    exact f.no_bad_zero _ _ hi
  obtain ⟨i,hi⟩ := hi
  exact ⟨_,⟨htb,hk'⟩,i,hi.le⟩

def spacing (n : ℕ) := ((n:ℝ)+2)*f.T

theorem spacing_pos (n : ℕ) : 0 < f.spacing n := mul_pos (by positivity) f.Tpos

theorem table (hx : f.P 1 s φ = φ) (hv : f.Visits γ (f.spacing n) s φ n) :
    ∃ (ψ : History c) (k : ℕ → ℕ), f.P 1 0 ψ = ψ ∧
      (∀ i < n, (f.A 0^k i) ψ ≠ 0 ∧ f.Weak γ ((f.A 0^k i) ψ)) ∧
      ∀ i j, i < j → j < n → n ≤ k j-k i := by
  obtain ⟨m,hm,hm'⟩ := f.integer_anchor s
  obtain ⟨v,hl,hv⟩ := hv
  have hp : f.T ≤ f.spacing n := by
    apply le_mul_of_one_le_left f.Tpos.le
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose! k hk using fun i (hi : i < n) =>
    f.block m hm (t := v i) (by linarith [(hl i hi).1]) (hl i hi).2
  have he := f.high one_pos hm hx
  rw [show f.P 1 (m*f.T) = f.P 1 0 by simpa using (f.perP 1).int_mul m 0] at he
  refine ⟨_,k,he,fun i hi => (hk i hi).2.2,fun i j hij hj => ?_⟩
  have ht := hv i j hij hj
  unfold spacing at ht
  have hh : (n:ℝ)+(k i:ℝ) ≤ k j := by
    apply le_of_mul_le_mul_right _ f.Tpos
    linarith [(hk i (hij.trans hj)).1,(hk j hj).2.1,f.Tpos]
  have hh' : n+k i ≤ k j := by exact_mod_cast hh
  omega

theorem visit_bound (hg : 0 < γ) (hp : f.Protects γ) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ s φ, f.P 1 s φ = φ → ¬ f.Visits γ D s φ N := by
  by_contra! hh
  have he (n : ℕ) : ∃ (ψ : History c) (k : ℕ → ℕ), f.P 1 0 ψ = ψ ∧
      (∀ i < n, (f.A 0^k i) ψ ≠ 0 ∧ f.Weak γ ((f.A 0^k i) ψ)) ∧
      ∀ i j, i < j → j < n → n ≤ k j-k i := by
    obtain ⟨s,φ,hx,hv⟩ := hh _ (f.spacing_pos n) n
    exact f.table hx hv
  choose x k hk using he
  have hu : Escaping (fun i n => k n i) := by
    intro i j hij
    apply tendsto_atTop_mono' along _ (tendsto_id.mono_left along_le)
    filter_upwards [(eventually_gt_atTop j).filter_mono along_le] with n hn
    exact (hk n).2.2 i j hij hn
  exact f.no_array hg hp hu x (fun n => (hk n).1) fun i =>
    ((eventually_gt_atTop i).filter_mono along_le).mono fun n hn => (hk n).2.1 i hn

end Floquet


end CyclicDelay
