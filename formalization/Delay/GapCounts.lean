module

public import Delay.EqualRadius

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


theorem count_at (hc : PowerCompact M) (hl : Listing M l) {a : ℝ → Prop}
    (ha : {z | Multiplier M z ∧ a ‖z‖}.Finite)
    (hm : ∀ x y, x ≤ y → a x → a y) (i : ℕ) :
    i < finrank ℂ (spectralPart M a) ↔ a ‖l i‖ := by
  have he := count_part hc hl a ha
  constructor
  · intro hi
    by_contra hn
    have hsub : {j | a ‖l j‖} ⊆ ↑(Finset.Iio i) := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun h => hn (hm _ _ (hl.1 h) hj))
    have h := encard_le_encard hsub
    rw [he,encard_coe_eq_coe_finsetCard,Nat.card_Iio,ENat.natCast_le_natCast] at h
    exact hi.not_ge h
  intro hi
  have hsub : ↑(Finset.Iic i) ⊆ {j | a ‖l j‖} :=
    fun j hj => hm _ _ (hl.1 (Finset.mem_Iic.mp hj)) hi
  have h := encard_le_encard hsub
  rw [he,encard_coe_eq_coe_finsetCard,Nat.card_Iic,ENat.natCast_le_natCast] at h
  exact h

theorem band_at (h : PowerCompact M) (hl : Listing M l) (hr : 0 < r) (i : ℕ) :
    i < finrank ℂ (band M r) ↔ r ≤ ‖l i‖ :=
  count_at h hl (a := fun y => r ≤ y) (finite_above h hr) (fun _ _ h₁ h₂ => h₂.trans h₁) i

theorem above_at (h : PowerCompact M) (hl : Listing M l) (hr : 0 < r) (i : ℕ) :
    i < finrank ℂ (above M r) ↔ r < ‖l i‖ :=
  count_at h hl (a := fun y => r < y)
    ((finite_above h hr).subset fun _ hz => ⟨hz.1,hz.2.le⟩) (fun _ _ h₁ h₂ => h₂.trans_le h₁) i

theorem gap_of_band (h : PowerCompact M) (hl : Listing M l) (hr : 0 < r)
    (he : finrank ℂ (band M r) = p+1) :
    ‖l (p+1)‖ < r ∧ r ≤ ‖l p‖ := by
  rw [← not_le,← band_at h hl hr,← band_at h hl hr,he]
  omega

theorem gap_impossible (h : PowerCompact M) (ht : TiedGap M p) (hp : parity c p) :
    ¬ AllGaps M := by
  rintro ⟨_,l,hl,hg⟩
  obtain ⟨r,hr,_,_,ha,hb⟩ := ht
  have hx := (band_at h hl hr (p+1)).mp hb
  have hh := (above_at h hl hr p).mpr.mt (not_lt.mpr ha)
  exact hh (hx.trans_lt (hg p hp))

theorem dim_after (h : PowerCompact M) (hl : Listing M l)
    (hg : ‖l (p+1)‖ < ‖l p‖) :
    finrank ℂ (above M ‖l (p+1)‖) = p+1 := by
  have hp := norm_pos_iff.mpr (hl.2.1 (p+1)).1
  have ha := (above_at h hl hp p).mpr hg
  have hb := (above_at h hl hp (p+1)).mp.mt (lt_irrefl _)
  omega

/-- Rows of fixed parity through P have prescribed ranks. All remaining
modulus groups have dimension two. -/
theorem all_gaps_of_ranks (h : PowerCompact M) (hi : {z | Multiplier M z}.Infinite)
    {P : ℕ} (hp : parity c P)
    (hlo : ∀ p, Level c P p → ∃ r, 0 < r ∧ finrank ℂ (band M r) = p+1)
    (hhi : ∀ z, Multiplier M z → P+1 ≤ finrank ℂ (above M ‖z‖) →
      finrank ℂ (ringSpace M ‖z‖) = 2) : AllGaps M := by
  obtain ⟨l,hl⟩ := listing h hi
  refine ⟨hi,l,hl,fun p => ?_⟩
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hpar
    rcases le_or_gt p P with hle|hgt
    · obtain ⟨r,hr,he⟩ := hlo p ⟨hpar,hle⟩
      obtain ⟨h₁,h₂⟩ := gap_of_band h hl hr he
      exact h₁.trans_le h₂
    have hg : P+2 ≤ p := by
      by_contra! hh
      have he : p = P+1 := by omega
      unfold parity at hp hpar
      rw [he,pow_succ,hp] at hpar
      rcases c.hδ with h|h <;> linarith
    have h' := ih (p-2) (by omega) (parity_minus_two hpar (by omega))
    have hdim := dim_after h hl h'
    have ht := hl.2.1 (p-2+1)
    have hpos := norm_pos_iff.mpr ht.1
    have hb := hhi _ ht (by rw [hdim];omega)
    have hk : finrank ℂ (band M ‖l (p-2+1)‖) = p+1 := by
      rw [band_add h hpos,hdim,hb]
      omega
    obtain ⟨h₁,h₂⟩ := gap_of_band h hl hpos hk
    exact h₁.trans_le h₂

end Sp

end CyclicDelay
