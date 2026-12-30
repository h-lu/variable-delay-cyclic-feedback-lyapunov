module

public import Delay.LeadingRadius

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


theorem Slice.kills (h : Slice A M r) {a C : ℝ} (ha : 0 < a) (hl : a < r)
    (hx : ∀ n : ℕ, ‖(A^n) x‖ ≤ a^n*C) : proj M r x = 0 := by
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  obtain ⟨F,hF,hf⟩ := h.fast (b := b) ⟨ha.trans hb,hb'⟩
  apply norm_le_zero_iff.mp
  apply force_zero ha hb (C := F*‖proj M r‖*C)
  intro n
  have he : (A^n) (proj M r x) = proj M r ((A^n) x) :=
    (h.map h (L := A^n) (fun x => congrArg (fun L : History c →L[ℝ] History c => L x)
      ((Commute.refl A).pow_left n).eq) x).symm
  apply (hf n _ (h.idem _)).trans
  rw [he]
  have := zero_le_one.trans hF
  apply le_trans (mul_le_mul_of_nonneg_left (((proj M r).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _))) this)
  exact le_of_eq (by ring)

structure Linked (M : ComplexOperator c) (X Y : Space c) (p : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  rank : finrank ℂ (band M r) = p+1
  lead : ∀ x, x ∈ X ↔ proj M r x = x
  slow : ∀ x, x ∈ Y ↔ proj M r x = 0

theorem matching (h : Slice A M r) (hx : Dim X (p+1)) (hp : IsCompl X Y)
    (he : lifted X ≤ band M r) (hh : ∀ y ∈ Y, proj M r y = 0) :
    Linked M X Y p r := by
  have hl (x : History c) (hx : x ∈ X) : proj M r x = x := by
    apply h.high_iff.mpr
    change embed c x ∈ (lowOp M r).ker
    rw [h.cut.ker_eq]
    apply he
    exact ⟨by rw [realPart_embed]; exact hx,by rw [imagPart_embed]; exact X.zero_mem⟩
  have hv (x : History c) : proj M r x ∈ X ∧ x - proj M r x ∈ Y := by
    have hu : x ∈ X ⊔ Y := by rw [hp.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add,hl y hy,hh z hz,add_zero,add_sub_cancel_left]
    exact ⟨hy,hz⟩
  have hX : (proj M r).range = X := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩; exact (hv x).1
    exact fun x hx => ⟨x,hl x hx⟩
  refine ⟨h.pos,by rw [band_rank h,hX,hx.2],fun x => ⟨hl x,?_⟩,fun x => ⟨hh x,?_⟩⟩
  · intro ht
    exact ht ▸ (hv x).1
  intro ht
  simpa [ht] using (hv x).2

theorem linked_exists (h : Complexifies A M) (hc : PowerCompact M) (hx : Dim X (p+1))
    (hp : IsCompl X Y) (ha : MapsTo A X X) (hn : ∀ x ∈ X, x ≠ 0 → A x ≠ 0)
    {w L : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hL : 0 < L)
    (hd : ∀ x ∈ X, x ≠ 0 → ∀ y ∈ Y, ∀ n : ℕ,
      ‖(A^n) y‖ ≤ L*w^n*(‖y‖/‖x‖)*‖(A^n) x‖) :
    ∃ r, Linked M X Y p r := by
  obtain ⟨μ,hμ,⟨v,hv,hv',he⟩,hh⟩ := min_eigen h hx ha hn
  obtain ⟨x,hx',hne,hb⟩ := component_bound h hv hv' he
  have hr := norm_pos_iff.mpr hμ
  have hs : Slice A M ‖μ‖ := ⟨h,hc,hr⟩
  refine ⟨_,matching hs hx hp hh (fun y hy => ?_)⟩
  apply hs.kills (mul_pos hw.1 hr) (mul_lt_of_lt_one_left hr hw.2)
    (C := L*(‖y‖/‖x‖)*‖v‖)
  intro n
  apply (hd x hx' hne y hy n).trans
  have := hw.1
  apply (mul_le_mul_of_nonneg_left (hb n) (by positivity)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

end Sp

end CyclicDelay
