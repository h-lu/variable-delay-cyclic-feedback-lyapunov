module

public import Delay.Control

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {p : Parameters} {d : Data c} {a s t ν : ℝ} {x y : Curve c}

def crossAt (f g : ℝ → ℝ) (s t : ℝ) := if t < s then f t else g t

theorem meas_cross {f g : ℝ → ℝ} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (s : ℝ) : AEMeasurable (crossAt f g s) volume := by
  refine ⟨fun t => if t < s then hf.mk f t else hg.mk g t,
    Measurable.ite measurableSet_Iio hf.measurable_mk hg.measurable_mk,?_⟩
  filter_upwards [hf.ae_eq_mk,hg.ae_eq_mk] with t ht ht'
  simp only [crossAt,ht,ht']

theorem InRange.cross {f g : ℝ → ℝ} {a b : ℝ} (hf : InRange f a b) (hg : InRange g a b)
    (s : ℝ) : InRange (crossAt f g s) a b := by
  refine ⟨meas_cross hf.1 hg.1 s,?_⟩
  filter_upwards [hf.2,hg.2] with t ht ht'
  unfold crossAt
  split <;> assumption

namespace Control
variable (g h : Control p d)

/-- At the join use the new control. Actual arguments satisfy their
pointwise restrictions even at the joining time. -/
def splice (s : ℝ) : Control p d where
  q := ⟨fun i => crossAt (g.q.a i) (h.q.a i) s,fun i => crossAt (g.q.b i) (h.q.b i) s,
    fun i => crossAt (g.q.back i) (h.q.back i) s⟩
  ξ := ⟨fun i => crossAt (g.ξ.read i) (h.ξ.read i) s,fun i t => by
    unfold crossAt
    split
    · exact g.ξ.band _ _
    · exact h.ξ.band _ _⟩
  u i := crossAt (g.u i) (h.u i) s
  perm := by
    refine ⟨⟨fun i => ⟨(g.perm.1.1 i).1.cross (h.perm.1.1 i).1 s,
      (g.perm.1.1 i).2.cross (h.perm.1.1 i).2 s⟩,
      fun j => (g.perm.1.2 j).cross (h.perm.1.2 j) s⟩,?_,?_⟩
    · intro j
      filter_upwards [g.perm.2.1 j,h.perm.2.1 j] with t hg hh
      simp only [crossAt]; split <;> assumption
    · refine fun i => ⟨meas_cross (g.perm.2.2 i).1 (h.perm.2.2 i).1 s,fun t => ?_⟩
      simp only [crossAt]
      split
      · exact (g.perm.2.2 i).2 _
      · exact (h.perm.2.2 i).2 _
  ctrl i := (g.ctrl i).cross (h.ctrl i) s

theorem splice_eq (s t : ℝ) : (g.splice h s).law t = if t < s then g.law t else h.law t := by
  funext φ i
  by_cases hh : t < s <;>
    simp [law,controlled,splice,rhs,reverseTerm,observe,crossAt,hh]

theorem splice_left (hx : (g.splice h s).run x a s) : g.run x a s := by
  apply hx.congr_law
  intro i
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [volume.ae_ne s] with u hu
  intro h'
  rw [g.splice_eq,ite_eq_left (h'.2.lt_of_ne hu)]

theorem splice_right (hx : (g.splice h s).run x s t) : h.run x s t := by
  apply hx.congr_law
  intro i
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards with u
  intro h'
  rw [g.splice_eq,ite_eq_right h'.1.not_gt]

/-- Solve once with spliced controls and identify both pieces by uniqueness. -/
theorem concatenate (hd : Admissible p ν d)
    (hx : g.run x a s) (hy : h.run y s t) (he : segment x s = segment y s) :
    ∃ z, Forward (g.splice h s).run z a ∧ segment z a = segment x a ∧
      segment z s = segment y s ∧ segment z t = segment y t := by
  obtain ⟨z,hz,hf⟩ := ((g.splice h s).bounds hd).exists_forward a (segment x a)
  have hs := ((g.bounds hd).unique (g.splice_left h (hf s hx.1)) hx hz).trans he
  exact ⟨z,hf,hz,hs,(h.bounds hd).unique
    (g.splice_right h (hf.later hx.1 t hy.1)) hy hs⟩

end Control

end CyclicDelay
