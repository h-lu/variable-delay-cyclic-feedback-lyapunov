module

public import Delay.LawPerturb

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {ν δ α : ℝ} {x y : Curve c} {ξ : Arguments c} {e : Signal c}

abbrev J := 4*f.b.M

theorem Jpos : 0 < f.J := mul_pos (by norm_num) f.b.pos

/-- Full-time controls at a common absolute tolerance. -/
structure Ctrl (ν : ℝ) where
  ξ : Arguments c
  u : Signal c
  actual : Actual f.η ξ ν
  norm : ∀ i, InRange (u i) (-1) 1

namespace Ctrl
variable {f} (g w : Ctrl f ν)

abbrev law := controlled f.q g.ξ (fun _ => ν) g.u

theorem bounds (hν : ν ∈ Icc 0 1) : LawBounds g.law f.J := by
  rw [show f.J = 3*f.b.M+f.b.M by unfold J; ring]
  exact (f.bounded.lawBounds fun i => (g.actual i).1).add
    (control_bounds f.b g.norm ⟨aemeasurable_const,Eventually.of_forall fun _ =>
      ⟨hν.1,hν.2.trans f.b.hM⟩⟩)

def splice (s : ℝ) : Ctrl f ν where
  ξ := ⟨fun i => crossAt (g.ξ.read i) (w.ξ.read i) s,fun i t => by
    unfold crossAt
    split
    · exact g.ξ.band _ _
    · exact w.ξ.band _ _⟩
  u i := crossAt (g.u i) (w.u i) s
  actual i := ⟨meas_cross (g.actual i).1 (w.actual i).1 s,fun t => by
    simp only [crossAt]
    split
    · exact (g.actual i).2 _
    · exact (w.actual i).2 _⟩
  norm i := (g.norm i).cross (w.norm i) s

theorem splice_eq (s t : ℝ) : (g.splice w s).law t = if t < s then g.law t else w.law t := by
  funext φ i
  by_cases hh : t < s <;> simp [law,controlled,splice,rhs,reverseTerm,observe,crossAt,hh]

theorem join (hν : ν ∈ Icc 0 1) (hx : Solves g.law x a s) (hy : Solves w.law y s t)
    (he : segment x s = segment y s) :
    ∃ z, Solves (g.splice w s).law z a t ∧ segment z a = segment x a ∧
      ∀ u ∈ Icc s t, segment z u = segment y u := by
  obtain ⟨z,hz,hf⟩ := ((g.splice w s).bounds hν).exists_forward a (segment x a)
  have hs : Solves g.law z a s := by
    apply (hf s hx.1).congr_law
    intro i
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne s] with u hu
    intro h'
    rw [g.splice_eq,ite_eq_left (h'.2.lt_of_ne hu)]
  have ht : Solves w.law z s t := by
    apply (hf.later hx.1 t hy.1).congr_law
    intro i
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with u hu
    rw [g.splice_eq,ite_eq_right hu.1.not_gt]
  have hh := ((g.bounds hν).unique hs hx hz).trans he
  exact ⟨z,hf t (hx.1.trans hy.1),hz,fun u hu => (w.bounds hν).unique (ht.restrict le_rfl hu.1 hu.2)
    (hy.restrict le_rfl hu.1 hu.2) hh⟩

end Ctrl

/-- All trajectories at this tolerance, with freely chosen controls. -/
def Run (ν : ℝ) : Evolution c := fun x s t => ∃ g : Ctrl f ν, Solves g.law x s t

theorem inc_run (hν : δ ≤ ν) (hξ : Actual f.η ξ δ) (he : MeasurableSignal e)
    (hx : Inclusion f.q ξ (fun _ => δ) e x s t) : f.Run ν x s t := by
  have ha : Actual f.η ξ ν := fun i => ⟨(hξ i).1,fun t => ((hξ i).2 t).trans hν⟩
  have hi : Inclusion f.q ξ (fun _ => ν) e x s t :=
    ⟨hx.1,fun i => (hx.2 i).mono fun _ h => h.trans (mul_le_mul_of_nonneg_right hν (norm_nonneg _))⟩
  exact ⟨⟨ξ,normalized (fun _ => ν) e x,ha,normalized_range aemeasurable_const he x⟩,hi.controlled⟩

theorem exact_run (hν : 0 ≤ ν) (hx : Solves (rhs f.q f.η) x s t) : f.Run ν x s t := by
  let g : Ctrl f ν := ⟨f.η,fun _ _ => 0,fun j => ⟨f.per.measurable j,fun t =>
    by rw [sub_self,abs_zero]; exact hν⟩,fun i =>
      ⟨aemeasurable_const,Eventually.of_forall fun _ => by simp⟩⟩
  refine ⟨g,?_⟩
  have hh : g.law = rhs f.q f.η := by funext u ψ i; simp [Ctrl.law,g,controlled]
  rw [hh]
  exact hx

namespace Run
variable {f}

theorem le (h : f.Run ν x s t) : s ≤ t := h.choose_spec.1

theorem restrict (h : f.Run ν x s t) (ha : s ≤ a) (hb : a ≤ b) (hc : b ≤ t) :
    f.Run ν x a b := ⟨_,h.choose_spec.restrict ha hb hc⟩

theorem grow (h : f.Run ν x s t) (hν : ν ∈ Icc 0 1) (ht : t-s ≤ R) :
    ‖segment x t‖ ≤ CyclicDelay.grow f.J R * ‖segment x s‖ :=
  (h.choose.bounds hν).grow h.choose_spec ht

theorem zero (h : f.Run ν x s t) (hν : ν ∈ Icc 0 1) (hx : segment x s = 0) :
    segment x t = 0 := (h.choose.bounds hν).zero_terminal h.choose_spec hx

theorem scale (h : f.Run ν x s t) (α : ℝ) : f.Run ν (α • x) s t := by
  obtain ⟨g,hg⟩ := h
  have hn (i : Row c) : InRange (fun t => Envelope.unit α*g.u i t) (-1) 1 := by
    refine ⟨aemeasurable_const.mul (g.norm i).1,?_⟩
    filter_upwards [(g.norm i).2] with t ht
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Envelope.abs_unit α)).trans (abs_le.mpr ht)
  refine ⟨⟨g.ξ,_,g.actual,hn⟩,hg.1,fun i => ⟨(hg.2 i).1.const_smul α,?_⟩⟩
  filter_upwards [(hg.2 i).2] with u hu
  have hh : Envelope.unit α*|α| = α := by
    by_cases h : α = 0
    · simp [h]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr h)
  convert hu.const_mul α using 1
  simp only [segment_smul,Ctrl.law,controlled,(rhs_linear _ _).scale,norm_smul,Real.norm_eq_abs]
  linear_combination (g.u i u*ν*‖segment x u‖) * hh

end Run

end Floquet


end CyclicDelay
