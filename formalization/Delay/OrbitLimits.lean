module

public import Delay.ChainHeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp

open Asymptotic Module End
variable {M : ComplexOperator c} {A : History c →L[ℝ] History c} {ρ : ℝ}
  {φ : History c} {kind : VectorKind} [Fintype (circle M ρ)]
  {x : circle M ρ → ComplexHistory c} {d : ℕ}


theorem around_lim {t : ℕ → ℤ}
    (ht : Tendsto (fun n => ‖(t n:ℂ)‖) along atTop)
    (hr : ∀ i : circle M ρ, Tendsto (fun n => (i.val/(ρ:ℂ))^(t n)) along (𝓝 1))
    (x : circle M ρ → ComplexHistory c) (d : ℕ) :
    Tendsto (fun n => (scaleAt ρ d (t n))⁻¹ • around x d (t n)) along
      (𝓝 (crown x d)) := by
  simp only [around,Finset.smul_sum,crown]
  apply tendsto_finsetSum (f := fun (i : circle M ρ) n =>
    (scaleAt ρ d (t n))⁻¹ • geom M i.val (x i) d (t n))
  exact fun i _ => geom_real_lim ht (hr i) M (x i) d

def approach (ρ : ℝ) (d : ℕ) (H : ℤ → History c) (t : ℕ → ℤ) (v : History c) :=
  Tendsto (fun n => (scaleAt ρ d (t n))⁻¹ • H (t n)) along (𝓝 v)

theorem approach_real {t : ℕ → ℤ}
    (hr : Tendsto (fun n => (scaleAt ρ d (t n))⁻¹ • around x d (t n)) along
      (𝓝 (crown x d))) :
    approach ρ d (fun k => realPart (around x d k)) t (realPart (crown x d)) := by
  refine ((takeReal c).continuous.continuousAt.tendsto.comp hr).congr' ?_
  filter_upwards with n
  exact realPart_rsmul _ _

namespace Height
variable (h : Height kind x φ d)
include h

theorem forward (ha : Complexifies A M) (n : ℕ) : around x d n = embed c ((A^n) φ) := by
  induction n with
  | zero => simpa using h.backZero
  | succ n ih =>
    rw [Nat.cast_succ,← h.next,ih,ha.embed_apply,pow_succ',mul_apply_eq_comp]

theorem limits (ha : Complexifies A M) :
    realPart (crown x d) ≠ 0 ∧ ∃ N : ℕ → ℕ, Tendsto N along atTop ∧
      approach ρ d (fun k => realPart (around x d k)) (fun n => N n) (realPart (crown x d)) ∧
      approach ρ d (fun k => realPart (around x d k)) (fun n => -(N n:ℤ)) (realPart (crown x d)) := by
  have hp := one_pos.trans_le h.rad
  obtain ⟨N,hN,hz⟩ := simultaneous (z := fun i : circle M ρ => i.val/(ρ:ℂ)) fun i => by
    rw [norm_div,i.property.2,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  have ht : Tendsto (fun n => (N n:ℝ)) along atTop := tendsto_natCast_atTop_atTop.comp hN
  have hu := around_lim (t := fun n => (N n:ℤ)) (M := M) (ρ := ρ)
    (by simpa using ht) (fun i => by simpa using hz i) x d
  have hv := around_lim (t := fun n => -(N n:ℤ)) (M := M) (ρ := ρ)
    (by simpa using ht) (fun i => by simpa using (hz i).inv₀ one_ne_zero) x d
  refine ⟨?_,N,hN,approach_real hu,approach_real hv⟩
  intro he
  apply h.crown_ne
  apply complexHistory_ext
  · exact he
  have hi := (takeImag c).continuous.continuousAt.tendsto.comp hu
  exact tendsto_nhds_unique hi (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
    change (0 : History c) = imagPart (_ • around x d (N n))
    rw [imagPart_rsmul,h.forward ha,imagPart_embed,smul_zero]))

end Height
end Sp

end CyclicDelay
