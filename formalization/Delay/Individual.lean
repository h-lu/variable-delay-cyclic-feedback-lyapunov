module

public import Delay.PeriodicObstruction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

theorem individual (c : Cycle) (q : Coeff c) (η : Arguments c) (T : ℝ)
    (hT : 0 < T) (hb : ∃ b, BoundedBy q b) (hp : PeriodicData q η T) :
    ∃ (U : Operators c) (M : ℝ → ComplexOperator c),
      Represents (Solves (rhs q η)) U ∧ (∀ s, Complexifies (U (s + T) s) (M s)) ∧
      ((∃ V, PeriodicIndex q η T V) ↔ SpectralTest .ordinary η T M) ∧
      (SpectralTest .ordinary η T M → ∃ V g, ChosenIndex q η T V g) ∧
      ((∃ V, PeriodicIndex q η T V ∧ RegularEnds (Solves (rhs q η)) V) ↔
        SpectralTest .generalized η T M) ∧
      (SpectralTest .generalized η T M → PersistentIndex q η T) ∧
      (¬ SpectralTest .generalized η T M → PeriodicObstruction q η T) := by
  obtain ⟨b,hq⟩ := hb
  obtain ⟨U,hU⟩ := hq.operators hp.measurable
  let f : Floquet c := ⟨q,η,T,hT,b,hq,hp,U,hU⟩
  refine ⟨U,f.M,hU,f.extM,⟨f.ordinary_necessity,?_⟩,f.ordinary,
    ⟨f.general_necessity,f.regular⟩,f.persistent,f.obstruction⟩
  intro h
  obtain ⟨V,_,hv⟩ := f.ordinary h
  exact ⟨V,hv.1⟩

end CyclicDelay
