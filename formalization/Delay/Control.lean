module

public import Delay.Returns

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- Full-time choices with the same nominal data. -/
structure Control (p : Parameters) (d : Data c) where
  q : Coeff c
  ξ : Arguments c
  u : Signal c
  perm : Permitted p d q ξ
  ctrl : ∀ i, InRange (u i) (-1) 1

variable {p : Parameters} {d : Data c} {x y : Curve c} {a z s t ν α : ℝ}
  {q : Coeff c} {ξ : Arguments c} {e : Signal c}

namespace Control
variable (g : Control p d)

abbrev law := controlled g.q g.ξ d.error g.u
abbrev run := Solves g.law

def trial (hd : Admissible p ν d) := Trial.ofPermitted g.perm hd g.ctrl

theorem bounds (hd : Admissible p ν d) : LawBounds g.law (4*p.bounds.M) :=
  g.perm.control_bounds hd g.ctrl

def defaultControl (hd : Admissible p ν d) : Control p d where
  q := ⟨fun _ _ => 0,fun _ _ => p.bounds.β,fun _ _ => 0⟩
  ξ := d.η
  u := fun _ _ => 0
  perm := by
    have hp := p.bounds.pos
    refine ⟨⟨fun i => ⟨⟨aemeasurable_const,Eventually.of_forall fun _ =>
      ⟨neg_nonpos.mpr hp.le,hp.le⟩⟩,
      ⟨aemeasurable_const,Eventually.of_forall fun _ => ⟨le_rfl,p.bounds.hβM⟩⟩⟩,
      fun _ => ⟨aemeasurable_const,Eventually.of_forall fun _ => ⟨le_rfl,hp.le⟩⟩⟩,?_,?_⟩
    · exact fun j => (hd.2.2.2.2.2.1 j).1.2.mono fun _ ht => ht.1
    · exact fun i => ⟨hd.1.measurable i,fun _ => by rw [sub_self,abs_zero]; exact hd.2.2.2.1.le⟩
  ctrl := fun _ => ⟨aemeasurable_const,Eventually.of_forall fun _ => ⟨by norm_num,by norm_num⟩⟩

def shift (h : ℝ) : Control p (d.shift h) :=
  ⟨g.q.shift h,g.ξ.shift h,shiftSignal g.u h,g.perm.shift h,fun i => (g.ctrl i).shift h⟩

theorem translate (hd : Admissible p ν d) (h : ℝ) (hx : Forward g.run x (a+h)) :
    Forward (g.shift h).run (shiftCurve x h) a :=
  Trial.translate (d := g.trial hd) h hx

def scale (α : ℝ) : Control p d where
  q := g.q
  ξ := g.ξ
  u i t := Envelope.unit α * g.u i t
  perm := g.perm
  ctrl i := by
    refine ⟨aemeasurable_const.mul (g.ctrl i).1,?_⟩
    filter_upwards [(g.ctrl i).2] with t ht
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Envelope.abs_unit α)).trans (abs_le.mpr ht)

theorem scale_law (α : ℝ) (t : ℝ) (φ : History c) (i : Row c) :
    (g.scale α).law t (α • φ) i = α*g.law t φ i := by
  simp only [law,controlled,scale,(rhs_linear g.q g.ξ).scale,norm_smul,Real.norm_eq_abs]
  have hh : Envelope.unit α*|α| = α := by
    by_cases h : α = 0
    · simp [h]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr h)
  linear_combination (g.u i t*d.error t*‖φ‖) * hh

theorem scale_forward (hx : Forward g.run x s) (α : ℝ) :
    Forward (g.scale α).run (α • x) s := by
  intro t ht
  refine ⟨ht,fun i => ⟨((hx t ht).2 i).1.const_smul α,?_⟩⟩
  filter_upwards [((hx t ht).2 i).2] with u hu
  rw [segment_smul,g.scale_law]
  exact hu.const_mul α

end Control

def permittedControl (hd : Admissible p ν d) (hq : Permitted p d q ξ)
    (he : MeasurableSignal e) (x : Curve c) : Control p d :=
  ⟨q,ξ,normalized d.error e x,hq,normalized_range hd.2.2.2.2.2.2.1.1 he x⟩

theorem Inclusion.run (hd : Admissible p ν d) (hq : Permitted p d q ξ)
    (he : MeasurableSignal e) (hx : Inclusion q ξ d.error e x s t) :
    (permittedControl hd hq he x).run x s t := hx.controlled

theorem LawBounds.zero_terminal {F : Law c} {K : ℝ} (h : LawBounds F K)
    (hx : Solves F x s t) (hz : segment x s = 0) : segment x t = 0 :=
  h.unique hx (h.solves_zero hx.1) hz


end CyclicDelay
