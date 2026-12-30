module

public import Delay.RealEmbedding

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Sp

variable {M N : ComplexOperator c} {r a b : ℝ} {A B L : History c →L[ℝ] History c}
  {φ : History c} {z : ComplexHistory c}

def lowOp (M : ComplexOperator c) (r : ℝ) :=
  if h : ∃ Q, Cut M r Q then h.choose else 0

def proj (M : ComplexOperator c) (r : ℝ) : History c →L[ℝ] History c :=
  1 - (takeReal c).comp (((lowOp M r).restrictScalars ℝ).comp (embed c))

theorem proj_apply (M : ComplexOperator c) (r : ℝ) (φ : History c) :
    proj M r φ = φ - realPart (lowOp M r (embed c φ)) := rfl

structure Slice (A : History c →L[ℝ] History c) (M : ComplexOperator c) (r : ℝ) : Prop where
  ext : Complexifies A M
  power : PowerCompact M
  pos : 0 < r

theorem Slice.cut (h : Slice A M r) : Cut M r (lowOp M r) := by
  have he := cut_exists h.power h.pos
  unfold lowOp
  rw [dite_eq_left he]
  exact he.choose_spec

theorem Slice.real_low (h : Slice A M r) (z : ComplexHistory c) :
    lowOp M r (embed c (realPart z)) = embed c (realPart (lowOp M r z)) := by
  apply h.cut.map h.cut h.power h.power (fun w => embed c (realPart w))
    zero_le_one (fun w => by simpa using norm_realPart w) _ _ z
  · intro w
    rw [(h.ext w).1,h.ext.embed_apply]
  · intro w v
    exact map_sub (embed c) (realPart w) (realPart v)

theorem Slice.imag_low (h : Slice A M r) (z : ComplexHistory c) :
    lowOp M r (embed c (imagPart z)) = embed c (imagPart (lowOp M r z)) := by
  apply h.cut.map h.cut h.power h.power (fun w => embed c (imagPart w))
    zero_le_one (fun w => by simpa using norm_imagPart w) _ _ z
  · intro w
    rw [(h.ext w).2,h.ext.embed_apply]
  · intro w v
    exact map_sub (embed c) (imagPart w) (imagPart v)

theorem Slice.proj_real (h : Slice A M r) (z : ComplexHistory c) :
    proj M r (realPart z) = realPart z - realPart (lowOp M r z) := by
  rw [proj_apply,h.real_low,realPart_embed]

theorem Slice.proj_imag (h : Slice A M r) (z : ComplexHistory c) :
    proj M r (imagPart z) = imagPart z - imagPart (lowOp M r z) := by
  rw [proj_apply,h.imag_low,realPart_embed]

theorem Slice.embed_proj (h : Slice A M r) (φ : History c) :
    embed c (proj M r φ) = embed c φ - lowOp M r (embed c φ) := by
  rw [proj_apply,map_sub,← h.real_low,realPart_embed]

theorem Slice.high_iff (h : Slice A M r) :
    proj M r φ = φ ↔ lowOp M r (embed c φ) = 0 := by
  rw [← (embed_inj c).eq_iff,h.embed_proj,sub_eq_self]

theorem Slice.low_iff (h : Slice A M r) :
    proj M r φ = 0 ↔ lowOp M r (embed c φ) = embed c φ := by
  rw [← (embed_inj c).eq_iff,h.embed_proj,map_zero,sub_eq_zero,eq_comm]

theorem Slice.idem (h : Slice A M r) (φ : History c) :
    proj M r (proj M r φ) = proj M r φ := by
  rw [h.high_iff,h.embed_proj,map_sub,Sp.idem h.cut.idem,sub_self]

theorem Slice.rest (h : Slice A M r) (φ : History c) :
    proj M r (φ-proj M r φ) = 0 := by
  rw [map_sub,h.idem,sub_self]

theorem Slice.finite (h : Slice A M r) : FiniteDimensional ℝ (proj M r).range := by
  have hf := h.cut.finite
  have := FiniteDimensional.trans ℝ ℂ (lowOp M r).ker
  let f : (lowOp M r).ker →ₗ[ℝ] History c :=
    (takeReal c).toLinearMap.comp (((lowOp M r).ker.subtype).restrictScalars ℝ)
  apply Submodule.finiteDimensional_of_le (S₂ := f.range)
  rintro _ ⟨x,rfl⟩
  refine ⟨⟨_,h.high_iff.mp (h.idem x)⟩,realPart_embed _⟩

theorem Slice.map (h : Slice A M r) (k : Slice B N r) (he : ∀ x, L (A x) = B (L x))
    (φ : History c) : proj N r (L φ) = L (proj M r φ) := by
  let C := complexExtension L
  have hc : Complexifies L C := complexifies_extension L
  have hi (z : ComplexHistory c) : C (M z) = N (C z) := by
    apply complexHistory_ext
    · rw [(hc _).1,(h.ext _).1,(k.ext _).1,(hc _).1,he]
    · rw [(hc _).2,(h.ext _).2,(k.ext _).2,(hc _).2,he]
  have ht := h.cut.map k.cut h.power k.power C (norm_nonneg _) C.le_opNorm hi (map_sub C)
  apply embed_inj c
  rw [k.embed_proj,← hc.embed_apply,ht,← hc.embed_apply,h.embed_proj,map_sub]

theorem Slice.commute (h : Slice A M r) (φ : History c) :
    proj M r (A φ) = A (proj M r φ) := h.map h (L := A) (fun _ => rfl) _

theorem Slice.slow (h : Slice A M r) :
    ∃ a ∈ Ioo 0 r, ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (φ : History c), proj M r φ = 0 →
      ‖(A^n) φ‖ ≤ C*a^n*‖φ‖ := by
  obtain ⟨a,ha,C,hC,hb⟩ := h.cut.slow h.power
  refine ⟨a,ha,C,hC,fun n φ he => ?_⟩
  have hh := hb n _ (h.low_iff.mp he)
  rwa [(h.ext.pow n).embed_apply,norm_embed,norm_embed] at hh

theorem Slice.fast (h : Slice A M r) (hb : b ∈ Ioo 0 r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (φ : History c), proj M r φ = φ →
      b^n*‖φ‖ ≤ C*‖(A^n) φ‖ := by
  obtain ⟨C,hC,hf⟩ := h.cut.fast hb
  refine ⟨C,hC,fun n φ he => ?_⟩
  have hh := hf n _ (h.high_iff.mp he)
  rwa [(h.ext.pow n).embed_apply,norm_embed,norm_embed] at hh

theorem Slice.back (h : Slice A M r) (hx : proj M r φ = φ) (n : ℕ) :
    ∃ ψ, proj M r ψ = ψ ∧ (A^n) ψ = φ := by
  obtain ⟨z,hz,he⟩ := h.cut.backward (h.high_iff.mp hx) n
  refine ⟨realPart z,by rw [h.proj_real,hz,realPart_zero,sub_zero],?_⟩
  rw [← ((h.ext.pow n) z).1,he,realPart_embed]

end Sp


end CyclicDelay
