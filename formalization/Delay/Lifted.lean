module

public import Delay.GapCounts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp
open Module End
variable {M : ComplexOperator c} {r s : ℝ} {μ z : ℂ} {l : ℕ → ℂ} {p i : ℕ}

variable {X Y : Space c} {A : History c →L[ℝ] History c} {x : History c} {v : ComplexHistory c}


def lifted (X : Space c) : Submodule ℂ (ComplexHistory c) where
  carrier := {v | realPart v ∈ X ∧ imagPart v ∈ X}
  zero_mem' := ⟨X.zero_mem,X.zero_mem⟩
  add_mem' := fun hv hw => ⟨X.add_mem hv.1 hw.1,X.add_mem hv.2 hw.2⟩
  smul_mem' a v hv := by
    change realPart (a • v) ∈ X ∧ imagPart (a • v) ∈ X
    rw [realPart_smul,imagPart_smul]
    exact ⟨X.sub_mem (X.smul_mem _ hv.1) (X.smul_mem _ hv.2),
      X.add_mem (X.smul_mem _ hv.2) (X.smul_mem _ hv.1)⟩

def pieces (X : Space c) : lifted X ≃ₗ[ℝ] X × X where
  toFun z := (⟨realPart z.val,z.property.1⟩,⟨imagPart z.val,z.property.2⟩)
  invFun u := ⟨assemble u.1.val u.2.val,by
    change realPart _ ∈ X ∧ imagPart _ ∈ X
    rw [realPart_assemble,imagPart_assemble]
    exact ⟨u.1.property,u.2.property⟩⟩
  left_inv z := Subtype.ext (assemble_parts _)
  right_inv u := Prod.ext (Subtype.ext (realPart_assemble _ _)) (Subtype.ext (imagPart_assemble _ _))
  map_add' _ _ := rfl
  map_smul' a z := Prod.ext (Subtype.ext (realPart_rsmul a z.val))
    (Subtype.ext (imagPart_rsmul a z.val))

theorem lifted_finite (hx : FiniteDimensional ℝ X) : FiniteDimensional ℂ (lifted X) := by
  have : FiniteDimensional ℝ (lifted X) := FiniteDimensional.of_injective
    (K := ℝ) (V := lifted X) (V₂ := X × X) (pieces X).toLinearMap (pieces X).injective
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (lifted X)

theorem lifted_rank (hx : FiniteDimensional ℝ X) : finrank ℂ (lifted X) = finrank ℝ X := by
  have := lifted_finite hx
  have : Module.Free ℂ (lifted X) := Module.Free.of_divisionRing ℂ (lifted X)
  have he := (finrank_mul_finrank ℝ ℂ (lifted X)).trans (pieces X).finrank_eq
  rw [finrank_prod,Complex.finrank_real_complex] at he
  omega

theorem lifted_band (h : Slice A M r) : lifted (proj M r).range = band M r := by
  rw [band,← h.cut.ker_eq]
  ext z
  change (realPart z ∈ (proj M r).range ∧ imagPart z ∈ (proj M r).range) ↔ lowOp M r z = 0
  have he (x : History c) : x ∈ (proj M r).range ↔ proj M r x = x := by
    constructor
    · rintro ⟨y,rfl⟩; exact h.idem y
    exact fun hx => ⟨x,hx⟩
  rw [he,he,h.proj_real,h.proj_imag,sub_eq_self,sub_eq_self]
  exact ⟨fun hh => complexHistory_ext hh.1 hh.2,fun hh => by simp [hh]⟩

theorem band_rank (h : Slice A M r) : finrank ℂ (band M r) = finrank ℝ (proj M r).range := by
  rw [← lifted_band h,lifted_rank h.finite]

theorem lifted_stable (h : Complexifies A M) (hx : MapsTo A X X) :
    ∀ z ∈ lifted X, M.toLinearMap z ∈ lifted X := by
  intro z hz
  change realPart (M z) ∈ X ∧ imagPart (M z) ∈ X
  rw [(h z).1,(h z).2]
  exact ⟨hx hz.1,hx hz.2⟩

theorem real_nonzero (hv : v ≠ 0) : realPart v ≠ 0 ∨ imagPart v ≠ 0 :=
  or_iff_not_imp_left.mpr fun hre him => hv (complexHistory_ext (not_not.mp hre) him)

end Sp

end CyclicDelay
