module

public import Delay.Inverse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- A concrete choice of all controls. The budget can be zero, which allows
exact and perturbed trajectories to be treated together in limit arguments. -/
structure Trial (c : Cycle) (p : Parameters) where
  η : Arguments c
  q : Coeff c
  ξ : Arguments c
  E : ℝ → ℝ
  u : Signal c
  ν : ℝ
  reg : Regular p η
  budget : 0 ≤ ν
  bounds : BoundedBy q p.bounds
  actual : Actual η ξ ν
  reverse : ∀ i t, (∫ v in η.read i t..t, backCoeff q i v) ≤ ν
  errors : InRange E 0 p.bounds.M
  errint : ∀ t, (∫ v in t-c.r..t, E v) ≤ ν
  ctrl : ∀ i, InRange (u i) (-1) 1

variable {p : Parameters} {η ξ : Arguments c} {q : Coeff c} {x : Curve c}
  {d : Data c} {a z s t B C σ ν : ℝ} {u : Signal c}

theorem Gated.on_interval (h : Gated η q) (hc : Clocks η) (i : Row c) (t : ℝ) :
    (∫ v in η.read i t..t, CyclicDelay.backCoeff q i v) = 0 := by
  rw [← intervalIntegral.integral_zero (a := η.read i t) (b := t) (μ := volume)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h.backCoeff i] with v hv
  rw [uIoc_of_le (sub_nonpos.mp (η.band _ _).2)]
  intro hw
  rcases hv with ⟨_,he⟩|he
  · exact (hw.1.not_ge ((lag_zero_read he).symm.trans_le ((hc i).2.monotone hw.2))).elim
  · exact he

theorem Permitted.reverse (h : Permitted p d q ξ) (hd : Admissible p ν d) (i : Row c) (t : ℝ) :
    (∫ v in d.η.read i t..t, backCoeff q i v) ≤ d.ν := by
  by_cases hi : i.val = 0
  · simp only [backCoeff,dite_eq_left hi,intervalIntegral.integral_zero]
    exact hd.2.2.2.1.le
  let j : Link c := ⟨i,hi⟩
  have hh := hd.2.2.2.2.2.1 j
  exact (intervalIntegral.integral_mono_ae (sub_nonpos.mp (d.η.band i t).2)
    ((h.1.backCoeff i).integrable _ _) (hh.1.integrable _ _)
    (by
      filter_upwards [h.2.1 j] with r hr
      rw [backCoeff,dite_eq_right hi]; exact hr)).trans (hh.2 t)

def Trial.ofPermitted (h : Permitted p d q ξ) (hd : Admissible p ν d)
    (hu : ∀ i, InRange (u i) (-1) 1) : Trial c p :=
  ⟨d.η,q,ξ,d.error,u,d.ν,hd.regular,hd.2.2.2.1.le,h.1,h.2.2,h.reverse hd,
    hd.2.2.2.2.2.2.1,hd.2.2.2.2.2.2.2,hu⟩

def Trial.ofExact (hr : Regular p η) (hb : BoundedBy q p.bounds) (hg : Gated η q) :
    Trial c p :=
  ⟨η,q,η,fun _ => 0,fun _ _ => 0,0,hr,le_rfl,hb,fun i => ⟨hr.clocks.measurable i,by simp⟩,
    fun i t => (hg.on_interval hr.clocks i t).le,
    ⟨aemeasurable_const,Eventually.of_forall fun _ => ⟨le_rfl,p.bounds.pos.le⟩⟩,by simp,
    fun _ => ⟨aemeasurable_const,Eventually.of_forall fun _ => ⟨by norm_num,by norm_num⟩⟩⟩

namespace Trial

variable (d : Trial c p)
abbrev law := controlled d.q d.ξ d.E d.u
abbrev run := Solves d.law

theorem exact_law (hr : Regular p η) (hb : BoundedBy q p.bounds) (hg : Gated η q) :
    (Trial.ofExact hr hb hg).law = rhs q η := by
  funext t φ i
  simp [law,controlled,ofExact]

theorem law_bounds : LawBounds d.law (4*p.bounds.M) := by
  rw [show 4*p.bounds.M = 3*p.bounds.M+p.bounds.M by ring]
  exact (d.bounds.lawBounds (fun i => (d.actual i).1)).add
    (control_bounds p.bounds d.ctrl d.errors)

theorem reverse_small (i : Row c) (w : ℝ) (hl : d.η.read i w ≤ s) (hst : s ≤ t)
    (ht : t ≤ w) : (∫ v in s..t, backCoeff d.q i v) ≤ d.ν := by
  have hb := d.bounds.backCoeff i
  apply le_trans _ (d.reverse i w)
  exact intervalIntegral.integral_mono_interval hl hst ht
    (ae_restrict_of_ae (hb.2.mono fun _ hv => hv.1)) (hb.integrable _ _)

theorem error_small (w : ℝ) (hl : w-c.r ≤ s) (hst : s ≤ t) (ht : t ≤ w) :
    (∫ v in s..t, d.E v) ≤ d.ν := by
  apply le_trans _ (d.errint w)
  exact intervalIntegral.integral_mono_interval hl hst ht
    (ae_restrict_of_ae (d.errors.2.mono fun _ hv => hv.1)) (d.errors.integrable _ _)

end Trial

end CyclicDelay
