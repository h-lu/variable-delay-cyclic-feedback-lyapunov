module

public import Delay.Generator

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet
open Auto Sp Module End
open scoped ComplexConjugate
variable {f : Floquet c} {s t r : ℝ} {x y : ComplexHistory c} {z w : ℂ}

abbrev shiftC (f : Floquet c) (t : ℝ) := complexExtension (f.evalTime t)
abbrev groupAt (f : Floquet c) (r : ℝ) := ringSpace f.baseM r

theorem at_period (f : Floquet c) : f.baseM = f.shiftC f.T := by
  simp [baseM,M,A,shiftC,evalTime]

theorem c0 (f : Floquet c) (x : ComplexHistory c) : f.shiftC 0 x = x := by
  exact complexHistory_ext (((complexifies_extension _ x).1).trans (f.eval_zero _))
    (((complexifies_extension _ x).2).trans (f.eval_zero _))

theorem continuous_shift (f : Floquet c) (x : ComplexHistory c) :
    Continuous fun t => f.shiftC (max 0 t) x := by
  have hh (φ : History c) := (f.rep.continuous 0 φ).comp_continuous
    (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  exact (continuous_assemble _).comp ((hh (realPart x)).prodMk (hh (imagPart x)))

namespace Stationary
variable (h : f.Stationary)
include h

theorem coeff : ConstantCoefficients f.q :=
  ⟨fun i => ⟨fun s t => by simpa using ((h (s-t)).1 i).1 t,
    fun s t => by simpa using ((h (s-t)).1 i).2 t⟩,
    fun j s t => by simpa using (h (s-t)).2.1 j t⟩

theorem delays (j : Row c) : Static (lag f.η j) :=
  fun s t => by simpa using ((h (s-t)).2.2 j).2 t

theorem shift_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ComplexHistory c) :
    f.shiftC t (f.shiftC s x) = f.shiftC (s+t) x := by
  apply complexHistory_ext <;> simp only [shiftC,(complexifies_extension _ _).1,
    (complexifies_extension _ _).2,h.add hs ht]

theorem shift_period (ht : 0 ≤ t) (x : ComplexHistory c) :
    f.shiftC t (f.baseM x) = f.baseM (f.shiftC t x) := by
  rw [f.at_period,h.shift_add f.Tpos.le ht,h.shift_add ht f.Tpos.le,add_comm]

theorem invariant (ht : 0 ≤ t) (hx : x ∈ f.groupAt r) : f.shiftC t x ∈ f.groupAt r := by
  apply part_induct (P := fun v => f.shiftC t v ∈ f.groupAt r) hx
  · rw [map_zero];exact Submodule.zero_mem _
  · intro x y hx hy;rw [map_add];exact Submodule.add_mem _ hx hy
  intro μ hm he v hv
  exact in_part (a := fun u => r = u) hm he
    (root_map (k := .generalized) (h.shift_period ht) hv)

def evolution (h : f.Stationary) (r : ℝ) : Flow (f.groupAt r) where
  V t := (f.shiftC (max 0 t)).restrict fun _ hv => h.invariant (le_max_left _ _) hv
  at_zero v := Subtype.ext (by change f.shiftC (max 0 0) _ = _;rw [max_self,c0];rfl)
  add s t hs ht v := Subtype.ext (by
    change f.shiftC (max 0 t) (f.shiftC (max 0 s) _) = f.shiftC (max 0 (s+t)) _
    rw [max_eq_right ht,max_eq_right hs,max_eq_right (add_nonneg hs ht),h.shift_add hs ht])
  cont v := (f.continuous_shift v.val).subtype_mk _

theorem evolution_val (ht : 0 ≤ t) (v : f.groupAt r) :
    ((h.evolution r).V t v).val = f.shiftC t v.val := by
  change f.shiftC (max 0 t) _ = _
  rw [max_eq_right ht]
  rfl

end Stationary
end Floquet

end CyclicDelay
