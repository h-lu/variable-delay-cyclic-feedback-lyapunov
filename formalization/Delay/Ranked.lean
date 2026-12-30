module

public import Delay.StoredAxes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- Construct all uniform choices before the data. The chosen index is
common to every equation on those data. -/
theorem rank_choices (c : Cycle) (p : Parameters) : ∃ k w, RankChoices c p k w := by
  obtain ⟨h,hh,hs⟩ := storage c p
  obtain ⟨w,hk⟩ := Design.make c p (axesScale h)
  obtain ⟨b,hb,hall⟩ := w.detect_all
  obtain ⟨r,hρ,hν⟩ := Tolerances.choose w hb
  let R : RankBounds := ⟨b,r.ε,r.factor,hb,r.radius,r.factor_pos⟩
  refine ⟨r.constants,R,r.uniform,?_⟩
  intro d hd
  change Admissible p r.ν d at hd
  refine ⟨r.index d,Tolerances.common hd,?_,?_⟩
  · obtain ⟨Y,hY⟩ := Tolerances.planes hh hs hd hk
    refine ⟨Y,fun k hl t => ?_⟩
    obtain ⟨hm,hi,hn⟩ := hY k hl t
    have hv (φ : History c) (hh : Inside (r.index d) k t φ) :=
      Tolerances.moments hd hl.2 hh hρ hν (hall k hl.2)
    exact ⟨hm,hi,hn,fun X hX => moment_rank X hb (fun φ hφ => hv _ (hX φ hφ)),hv⟩
  · intro q ξ hq e he
    exact ⟨fun n hn x s t hx => Tolerances.strong hd hn (hx.run hd hq he),
      fun x s hx ha t ht => Tolerances.fast hd (g := permittedControl hd hq he x)
        (fun v hv => (hx v hv).run hd hq he) ha ht⟩


end CyclicDelay
