module

public import Delay.WeightedEntry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {p : Parameters} {w : Design c p} {d : Data c} {r : Tolerances w}

namespace Tolerances

def constants (r : Tolerances w) : Constants := ⟨r.ν,w.D,w.P,r.ε,r.gain⟩

theorem uniform (r : Tolerances w) : Uniform c p r.constants :=
  ⟨r.budget,w.Dpos,w.par,w.target,r.radius,fun B _ => r.gain_pos B⟩

/-- First fix the entire index. Each individual trajectory and signal then
determines an allowed normalized control used only to check that index. -/
theorem common (hd : Admissible p r.ν d) : Common p r.constants d (r.index d) := by
  refine ⟨?_,r.closed d,conic hd,symmetries hd,fun q ξ hq => ⟨hq.controlIVP hd,?_⟩⟩
  · intro t φ hh
    obtain ⟨k,he,hk,_⟩ := spec hh
    exact ⟨k,hk.2,hk.1,he⟩
  intro e he
  let g := permittedControl hd hq he
  refine ⟨fun x s t hx => decrease hd (g x) _ _ _ (hx.run hd hq he),
    fun x hx => finite hd (g x) x (fun s t hst => (hx s t hst).run hd hq he),
    fun B hB x s t ht hx => bound hd (g x) B hB x s t ht (hx.run hd hq he),?_⟩
  rintro x t ⟨hx,hh⟩
  exact endpoint hd (g x) x t ⟨hx.run hd hq he,hh⟩

end Tolerances

/-- Theorem B. Uniform common functional for the full inclusion. -/
theorem robust (c : Cycle) (p : Parameters) :
    ∃ k, Uniform c p k ∧ ∀ d : Data c, Admissible p k.ν₀ d → ∃ V, Common p k d V := by
  obtain ⟨w,_⟩ := Design.make c p (fun _ => 0)
  obtain ⟨r,_,_⟩ := Tolerances.choose w one_pos
  exact ⟨r.constants,r.uniform,fun d hd => ⟨r.index d,Tolerances.common hd⟩⟩


end CyclicDelay
