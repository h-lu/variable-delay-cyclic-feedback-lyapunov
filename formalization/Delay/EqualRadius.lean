module

public import Delay.SpectralList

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


theorem disjoint_above (M : ComplexOperator c) (r : ℝ) :
    Disjoint (above M r) (ringSpace M r) := by
  let S := {z : ℂ | Multiplier M z ∧ r < ‖z‖}
  let T := {z : ℂ | Multiplier M z ∧ r = ‖z‖}
  have hd : Disjoint S T := Set.disjoint_left.mpr fun _ hs ht => hs.2.ne ht.2
  have hi := (independent_maxGenEigenspace M.toLinearMap).disjoint_biSup_biSup hd
  apply hi.mono
  · exact iSup_le fun z _ hx => Submodule.mem_iSup_of_mem z.val
      (Submodule.mem_iSup_of_mem (show z.val ∈ S from z.property) hx)
  exact iSup_le fun z _ hx => Submodule.mem_iSup_of_mem z.val
    (Submodule.mem_iSup_of_mem (show z.val ∈ T from z.property) hx)

theorem join_ring (M : ComplexOperator c) (r : ℝ) :
    above M r ⊔ ringSpace M r = band M r := by
  refine le_antisymm (sup_le (part_le fun _ hx => le_of_lt hx)
    (part_le fun _ hx => le_of_eq hx)) (iSup_le fun i => ?_)
  rcases i.property.2.eq_or_lt with he|he
  · exact le_sup_of_le_right (le_iSup_of_le ⟨i.val,i.property.1,he⟩ le_rfl)
  exact le_sup_of_le_left (le_iSup_of_le ⟨i.val,i.property.1,he⟩ le_rfl)

theorem band_add (h : PowerCompact M) (hr : 0 < r) :
    finrank ℂ (band M r) = finrank ℂ (above M r) + finrank ℂ (ringSpace M r) := by
  have := above_finite h hr
  have := ring_finite h hr
  have he := Submodule.finrank_sup_add_finrank_inf_eq (above M r) (ringSpace M r)
  rw [join_ring,(disjoint_above M r).eq_bot,finrank_bot,add_zero] at he
  exact he

theorem in_part {a : ℝ → Prop} (hm : Multiplier M μ) (ha : a ‖μ‖) :
    root M μ ≤ spectralPart M a :=
  le_iSup_of_le (⟨μ,hm,ha⟩ : {z : ℂ // Multiplier M z ∧ a ‖z‖}) le_rfl

theorem part_induct {a : ℝ → Prop} {P : ComplexHistory c → Prop} {x : ComplexHistory c}
    (hx : x ∈ spectralPart M a) (h0 : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ z, Multiplier M z → a ‖z‖ → ∀ x ∈ root M z, P x) : P x := by
  apply Submodule.iSup_induction _ (motive := P) hx _ h0 add
  exact fun i => step _ i.property.1 i.property.2

theorem jump (h : PowerCompact M) (hr : 0 < r) (hl : 3 ≤ finrank ℂ (ringSpace M r)) :
    ∃ p, parity c p ∧ TiedGap M p := by
  let k := finrank ℂ (above M r)
  have he : ∃ p, k ≤ p ∧ p ≤ k+1 ∧ parity c p := by
    rcases neg_one_pow_eq_or ℝ k with hk|hk <;> rcases c.hδ with hd|hd
    · exact ⟨k,le_rfl,by omega,hk.trans hd.symm⟩
    · exact ⟨k+1,by omega,le_rfl,by simp [parity,pow_succ,hk,hd]⟩
    · exact ⟨k+1,by omega,le_rfl,by simp [parity,pow_succ,hk,hd]⟩
    exact ⟨k,le_rfl,by omega,hk.trans hd.symm⟩
  obtain ⟨p,hp,hp',hd⟩ := he
  refine ⟨p,hd,r,hr,above_finite h hr,band_finite h hr,hp,?_⟩
  change p+2 ≤ finrank ℂ (band M r)
  rw [band_add h hr]
  unfold k at hp'
  omega

end Sp

end CyclicDelay
