module

public import Delay.Finite
public import Delay.Forbidden

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


theorem graph_sufficient (η : Arguments c) (hη : Clocks η) (J : Set (Link c))
    (hJ : GraphCondition η J) : Universal η J := by
  intro q hq
  obtain ⟨q',b',hg,hb,he⟩ := hJ.realization hη hq
  rw [← he]
  exact ⟨_,Variation.graphIndex_basic hη hb hg⟩

/-- Theorem A, thm:graph. -/
theorem graph (c : Cycle) (η : Arguments c) (hη : Clocks η) (J : Set (Link c)) :
    (∀ q, OfPattern J q → WellPosed (Solves (rhs q η))) ∧
    (GraphCondition η J → Universal η J) ∧
    (ZeroOrPositive η ∨ Recurrent η →
      (Universal η J ↔ GraphCondition η J) ∧ (¬ GraphCondition η J → GraphFailure η J)) := by
  exact ⟨graph_wellPosed c η hη J,graph_sufficient η hη J,
    fun hc => ⟨⟨graph_necessary c η hη J hc,graph_sufficient η hη J⟩,graph_failure c η hη J hc⟩⟩

end CyclicDelay
