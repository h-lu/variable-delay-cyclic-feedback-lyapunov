module

public import Delay.SingleBlock
public import Delay.DoubleBlock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

/-- The counterexample clause of Theorem A. The clock arguments are fixed
throughout, including in the positive two-row case. -/
theorem graph_failure (c : Cycle) (η : Arguments c) (hη : Clocks η) (J : Set (Link c))
    (hc : ZeroOrPositive η ∨ Recurrent η) (hf : ¬ GraphCondition η J) :
    GraphFailure η J := by
  obtain ⟨k,hk,h⟩ := forbidden_slots hη hc hf
  rcases h with ⟨hm,h,hh,hs⟩|⟨hm,hs⟩
  · exact Prescribe.single_failure hη hk hm hh hs
  · exact Prescribe.double_failure hη hk hm hs

theorem graph_necessary (c : Cycle) (η : Arguments c) (hη : Clocks η) (J : Set (Link c))
    (hc : ZeroOrPositive η ∨ Recurrent η) (hu : Universal η J) :
    GraphCondition η J := by
  by_contra hf
  exact (graph_failure c η hη J hc hf).not_universal hu

end CyclicDelay
