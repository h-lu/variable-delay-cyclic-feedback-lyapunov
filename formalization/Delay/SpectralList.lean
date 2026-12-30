module

public import Delay.Multiplicity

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


def copies (M : ComplexOperator c) :=
  {x : ℂ × ℕ | Multiplier M x.1 ∧ x.2 < multiplicity M x.1}

abbrev label (x : copies M) := x.val.1

theorem copy_iff (h : PowerCompact M) :
    range (@label c M) = {z | Multiplier M z} := by
  ext μ
  constructor
  · rintro ⟨x,rfl⟩; exact x.property.1
  intro he
  exact ⟨⟨(μ,0),he,mult_pos h he⟩,rfl⟩

def fiber (hz : Multiplier M μ) : {x : copies M // label x = μ} ≃ Fin (multiplicity M μ) where
  toFun x := ⟨x.val.val.2,x.val.property.2.trans_eq (congrArg (multiplicity M) x.property)⟩
  invFun i := ⟨⟨(μ,i.val),hz,i.isLt⟩,rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
  right_inv _ := rfl

theorem finite_copies (h : PowerCompact M) (x : copies M) :
    {y : copies M | ‖label x‖ ≤ ‖label y‖}.Finite := by
  apply Set.Finite.of_finite_fibers label
  · apply (finite_above h (norm_pos_iff.mpr x.property.1.1)).subset
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y.property.1,hy⟩
  rintro _ ⟨y,_,rfl⟩
  have : Finite {v : copies M // label v = label y} :=
    Finite.of_equiv _ (fiber y.property.1).symm
  exact (Set.toFinite {v : copies M | label v = label y}).subset fun _ hv => hv.2

theorem listing (h : PowerCompact M) (hi : {z | Multiplier M z}.Infinite) : ∃ l, Listing M l := by
  have : Infinite (copies M) := by
    by_contra! hf
    exact hi (copy_iff h ▸ finite_range label)
  obtain ⟨e,he⟩ := decreasing_enum (fun x : copies M => ‖label x‖) (finite_copies h)
  refine ⟨fun i => label (e i),he,fun i => (e i).property.1,fun z hz => ?_⟩
  let g : {i : ℕ // label (e i) = z} ≃ Fin (multiplicity M z) :=
    (e.subtypeEquiv (q := fun x => label x = z) (fun _ => Iff.rfl)).trans (fiber hz)
  obtain ⟨i,hi⟩ := g.symm ⟨0,mult_pos h hz⟩
  refine ⟨⟨i,hi⟩,root_finite h hz.1,?_⟩
  rw [encard_ofPred,ENat.card_congr g,ENat.card_eq_coe_fintype_card,Fintype.card_fin]

theorem count_part (h : PowerCompact M) (hl : Listing M l) (a : ℝ → Prop)
    (ha : {z | Multiplier M z ∧ a ‖z‖}.Finite) :
    {i | a ‖l i‖}.encard = (finrank ℂ (spectralPart M a):ℕ∞) := by
  let S := {z | Multiplier M z ∧ a ‖z‖}
  let : Fintype S := ha.fintype
  have hn (i : ℕ) : a ‖l i‖ ↔ l i ∈ S := ⟨fun hi => ⟨hl.2.1 _,hi⟩,And.right⟩
  let V (z : S) := {i | l i = z.val}
  have he (z : S) : (V z).encard = (multiplicity M z.val:ℕ∞) := (hl.2.2 _ z.property.1).2.2
  let : ∀ z : S, Fintype (V z) := fun z => (finite_of_encard_eq_coe (he z)).fintype
  have hc (z : S) : Fintype.card (V z) = multiplicity M z.val := by
    apply ENat.natCast_inj.mp
    rw [← he z]
    exact (ENat.card_eq_coe_fintype_card).symm
  rw [encard_ofPred,← ENat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype l hn),
    ENat.card_eq_coe_fintype_card,Fintype.card_sigma,part_dimension h a]
  exact congrArg (Nat.cast : ℕ → ℕ∞) (Finset.sum_congr rfl fun z _ => hc z)

end Sp

end CyclicDelay
