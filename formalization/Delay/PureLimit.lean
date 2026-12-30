module

public import Delay.Coordinates

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp

open Module End Asymptotic
variable {M : ComplexOperator c} {A : History c →L[ℝ] History c}

variable [Fintype (AtLeastOne M)] {x : Parts M} {r : ℝ}

theorem component_zero (h : Slice A M r) (hx : Frame x)
    (hi : proj M r (total x) = 0) (i : AtLeastOne M) (hr : r ≤ ‖i.val‖) :
    x i = 0 := by
  let y (j : AtLeastOne M) := x j - lowOp M r (x j)
  have he : ∑ j, y j = 0 := by
    unfold y
    rw [Finset.sum_sub_distrib,← map_sum,← hx.real,← h.embed_proj,hi,map_zero]
  have hv : Valid y := by
    intro j
    have hz := hx.good j
    exact Submodule.sub_mem _ hz
      (mapsTo_maxGenEigenspace_of_comm (comm_lin h.cut.commute.symm) j.val hz)
  simpa [y,h.cut.high hr (hx.good i)] using sum_indep hv he i

theorem component_high (h : Slice A M r) (hx : Frame x)
    (hi : proj M r (total x) = total x) (i : AtLeastOne M) (hne : x i ≠ 0) :
    r ≤ ‖i.val‖ := by
  let y (j : AtLeastOne M) := lowOp M r (x j)
  have he : ∑ j, y j = 0 := by
    unfold y
    rw [← map_sum,← hx.real,h.high_iff.mp hi]
  have hv : Valid y := fun j =>
    mapsTo_maxGenEigenspace_of_comm (comm_lin h.cut.commute.symm) j.val (hx.good j)
  exact le_of_not_gt fun hlt => hne ((h.cut.low hlt (hx.good i)).symm.trans (sum_indep hv he i))

theorem Frame.pure (h : Slice A M 1) (hx : Frame x)
    (hp : ∀ r : ℝ, 0 < r → proj M r (total x) = 0 ∨ proj M r (total x) = total x)
    (he : ∀ i, M (x i) = i.val • x i) :
    ∃ i : AtLeastOne M, total x ∈ modulusSpace .ordinary M ‖i.val‖ := by
  have ha (i j : AtLeastOne M) (hi : x i ≠ 0) (hj : x j ≠ 0) : ‖i.val‖ ≤ ‖j.val‖ := by
    have hr := one_pos.trans_le i.property.2
    have hs : Slice A M ‖i.val‖ := ⟨h.ext,h.power,hr⟩
    rcases hp _ hr with hl|hl
    · exact (hi (component_zero hs hx hl _ le_rfl)).elim
    exact component_high hs hx hl j hj
  have hne : x ≠ 0 := fun hz => by have := hx.unit; simp [hz] at this
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨i,?_⟩
  rw [total_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : x j = 0
  · rw [hj,realPart_zero]; exact Submodule.zero_mem _
  exact modulus_real (le_antisymm (ha j i hj hi) (ha i j hi hj)) (mem_eigenspace_iff.mpr (he j))

end Sp

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

theorem dynamics_limit (hr : 0 < r) {X Y : ℕ → History c} {k : ℕ → ℕ}
    (ht : Tendsto k along atTop) (hx : Tendsto X along (𝓝 φ)) (hy : Tendsto Y along (𝓝 ψ))
    (he : ∀ᶠ n in along, ∃ a : ℝ, Y n = a • (f.A s^k n) (X n)) :
    f.P r s φ = 0 ∨ f.P r s ψ = ψ := by
  obtain ⟨w,hw,C,_,h⟩ := f.ratio hr
  have ha := (f.P r s).continuous.continuousAt.tendsto.comp hx
  have hb := (f.P r s).continuous.continuousAt.tendsto.comp hy
  have hc := (tendsto_pow_atTop_nhds_zero_of_lt_one hw.1.le hw.2).comp ht
  have hd := (((hc.const_mul C).mul (hx.sub ha).norm).mul hb.norm)
  rw [mul_zero,zero_mul,zero_mul] at hd
  have hl : ‖ψ-f.P r s ψ‖*‖f.P r s φ‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((hy.sub hb).norm.mul ha.norm) hd
    filter_upwards [he] with n hn
    obtain ⟨a,hne⟩ := hn
    simp only [Function.comp_apply,hne,map_smul,f.proj_pow hr,← smul_sub,← map_sub,
      norm_smul]
    have hh := mul_le_mul_of_nonneg_left (h (k n) s (X n)) (norm_nonneg a)
    convert hh using 1 <;> ring
  by_cases hφ : f.P r s φ = 0
  · exact .inl hφ
  right
  by_contra hn
  exact (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn)))
    (norm_pos_iff.mpr hφ)).not_ge hl

end Floquet


end CyclicDelay
