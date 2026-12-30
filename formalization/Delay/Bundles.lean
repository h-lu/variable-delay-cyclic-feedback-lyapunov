module

public import Delay.Motion
public import Delay.ObserveLimit
public import Delay.Recenter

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

variable {S T : ℕ → ℝ} {x : ℕ → History c}

theorem fixed_range (hr : 0 < r) (s : ℝ) (x : History c) :
    x ∈ (f.P r s).range ↔ f.P r s x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact f.idem hr s _
  · intro hx
    exact ⟨x,hx⟩

theorem finite_group (hr : 0 < ρ) (s : ℝ) (k : VectorKind) :
    FiniteDimensional ℝ (modulusSpace k (f.M s) ρ) := by
  have hf : FiniteDimensional ℝ (f.P ρ s).range := (f.slice hr s).finite
  apply Submodule.finiteDimensional_of_le (S₂ := (f.P ρ s).range)
  exact fun x hx => (f.fixed_range hr s x).mpr ((f.slice hr s).modulus_high le_rfl hx)

theorem inverse_group (hr : 0 < ρ) (hx : φ ∈ modulusSpace k (f.M s) ρ) :
    ∃ ψ ∈ modulusSpace k (f.M s) ρ, f.A s ψ = φ := by
  let V := modulusSpace k (f.M s) ρ
  have hi (x : History c) (h : x ∈ V) : f.A s x ∈ V := by
    have he := f.modulus (le_add_of_nonneg_right (a := s) f.Tpos.le) h
    rw [f.perM s] at he
    exact he
  let L : V →ₗ[ℝ] V := (f.A s).toLinearMap.restrict hi
  have hf := f.finite_group hr s k
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x he
    have hzero : f.A s x = 0 := congrArg Subtype.val he
    obtain ⟨_,_,hb⟩ := f.inverse_A hr s
    have hh := hb _ ((f.slice hr s).modulus_high le_rfl x.property)
    rw [hzero,norm_zero,mul_zero] at hh
    exact Subtype.ext (norm_le_zero_iff.mp hh)
  obtain ⟨x,hx'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) rfl).mp hinj ⟨φ,hx⟩
  exact ⟨_,x.property,congrArg Subtype.val hx'⟩

theorem lift_high (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc 0 f.T, ∀ x, f.P r s x = x →
      ∃ y, f.P r 0 y = y ∧ f.U s 0 y = x ∧ ‖y‖ ≤ C*‖x‖ := by
  obtain ⟨C,hC,h⟩ := f.inverse_A hr 0
  refine ⟨C*f.W f.T,mul_pos hC (f.Wpos _),fun s hs x hx => ?_⟩
  have ht : s ∈ Icc (0:ℝ) (0+f.T) := by simpa using hs
  obtain ⟨y,hy,hu,_⟩ := f.factor hr ht x
  rw [hx] at hu
  refine ⟨y,hy,hu,(h y hy).trans ?_⟩
  unfold A
  rw [← f.rep.compose ht.1 ht.2,hu,mul_assoc]
  exact mul_le_mul_of_nonneg_left (f.bound ht.2 (by linarith [ht.1]) _) hC.le

theorem high_limit (hr : 0 < r) (hs : Tendsto S along (𝓝 s))
    (hp : ∀ᶠ n in along, S n ∈ Icc 0 f.T)
    (hx : ∀ᶠ n in along, f.P r (S n) (x n) = x n ∧ ‖x n‖ ≤ R) :
    ∃ φ, f.P r s φ = φ ∧ Tendsto x along (𝓝 φ) := by
  obtain ⟨C,hC,hl⟩ := f.lift_high hr
  let V := (f.P r 0).range
  have hd : FiniteDimensional ℝ V := (f.slice hr 0).finite
  have := FiniteDimensional.proper ℝ V
  have he : ∀ᶠ n in along, ∃ y : V, f.U (S n) 0 y = x n ∧ ‖y‖ ≤ C*R := by
    filter_upwards [hp,hx] with n hn he
    obtain ⟨y,hy,hu,hb⟩ := hl _ hn _ he.1
    exact ⟨⟨y,y,hy⟩,hu,hb.trans (mul_le_mul_of_nonneg_left he.2 hC.le)⟩
  obtain ⟨y,hy⟩ := along_choice he
  obtain ⟨z,hz⟩ := bounded_limit (hy.mono fun _ hn => hn.2)
  have hz' : Tendsto (fun n => (y n).val) along (𝓝 z.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz
  have ht := hp.mono fun n hn => hn.1
  exact ⟨_,f.high hr (ge_of_tendsto hs ht) ((f.fixed_range hr _ _).mp z.property),
    (f.fixed_start hs hz' ht).congr' (hy.mono fun _ h => h.1)⟩

theorem proj_bound (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s x, ‖f.P r s x‖ ≤ C*‖x‖ := by
  obtain ⟨C,hC,h⟩ := f.inverse_A hr 0
  let G := f.W f.T
  have hG : 0 < G := f.Wpos _
  refine ⟨max 1 (G*C*‖f.P r 0‖*G),le_max_left _ _,fun s x => ?_⟩
  obtain ⟨u,hu,n,rfl⟩ := phase s f.Tpos
  rw [(f.perP r).int_mul n u]
  have ht : u ∈ Icc (0:ℝ) (0+f.T) := by simpa using hu
  obtain ⟨y,hy,he,ha⟩ := f.factor hr ht x
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
  rw [← he,mul_assoc,mul_assoc,mul_assoc]
  apply (f.bound ht.1 (by simpa using hu.2 : u-0 ≤ f.T) _).trans
  apply mul_le_mul_of_nonneg_left _ hG.le
  apply (h y hy).trans
  rw [ha]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply ((f.P r 0).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left (f.bound ht.2 (by linarith [ht.1]) _) (norm_nonneg _)

theorem group_limit (hr : 0 < ρ) (hs : Tendsto S along (𝓝 s)) (hx : Tendsto x along (𝓝 φ))
    (hp : ∀ᶠ n in along, S n ∈ Icc 0 f.T)
    (h : ∀ᶠ n in along, x n ∈ modulusSpace k (f.M (S n)) ρ) :
    φ ∈ modulusSpace k (f.M s) ρ := by
  have hm := isClosed_Icc.mem_of_tendsto hs hp
  have hh : f.U f.T s φ ∈ modulusSpace k (f.M 0) ρ := by
    have := f.finite_group hr 0 k
    apply (modulusSpace k (f.M 0) ρ).isClosed_of_finiteDimensional.mem_of_tendsto
      (f.joint hs (tendsto_const_nhds (x := f.T)) hx (hp.mono fun _ hn => hn.2))
    filter_upwards [hp,h] with n hn hn'
    have he := f.modulus hn.2 hn'
    rwa [show f.M f.T = f.M 0 by simpa using f.perM 0] at he
  have he := f.modulus hm.1 hh
  have ht : f.U s 0 (f.U f.T s φ) = f.A s φ := by
    nth_rw 1 [← f.per.operator f.bounded f.rep hm.1]
    rw [zero_add,f.rep.compose hm.2 (le_add_of_nonneg_left hm.1)]
  rw [ht] at he
  obtain ⟨ψ,hψ,hu⟩ := f.inverse_group hr he
  have hh' : f.P ρ s φ = φ := tendsto_nhds_unique (f.jointP hr hs hx)
    (hx.congr' (h.mono fun n hn => ((f.slice hr _).modulus_high le_rfl hn).symm))
  obtain ⟨_,_,hi⟩ := f.inverse_A hr s
  have hb := hi (φ-ψ) (by
    rw [map_sub,hh',show f.P ρ s ψ = ψ from (f.slice hr s).modulus_high le_rfl hψ])
  rw [map_sub,hu,sub_self,norm_zero,mul_zero] at hb
  rwa [sub_eq_zero.mp (norm_le_zero_iff.mp hb)]

end Floquet


end CyclicDelay
