module

public import Delay.GuardPast
public import Delay.Obstruction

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
variable {ε : ℝ}
namespace Policy
variable {f} (w : f.Policy ε)

theorem endpoints (hn : ν ∈ Icc 0 w.δ) (hm : f.Margin ε) (hξ : Actual f.η ξ ε) :
    Endpoints (f.Run ν) (w.index ν) f.η ξ w.length ε := by
  rintro x t ⟨hx,hz,he,hf⟩
  obtain ⟨r,hr,hg,hj⟩ := w.spec (he.trans_lt hf)
  have hv := he.symm.trans hj
  obtain ⟨hnear,hl⟩ := w.land hn hr hx hg
  constructor
  · have hb := hnear.bound w.small.2
    have hp := pos_of_mul_pos_right ((norm_pos_iff.mpr hz).trans_le hb)
      (by norm_num : (0:ℝ) ≤ 2)
    have hi := w.inside hn hr
      (hb.trans_lt (mul_lt_mul_of_pos_right (threshold_gt w.small.1) hp)) hl
    filter_upwards [hi,(w.closed hn).no_lower hv] with z hc hz'
    rw [hv]
    exact le_antisymm (w.le_number hr hc) hz'
  apply hm r hr t _ _ ξ hξ
  refine ⟨hnear,fun a ha ht => ?_⟩
  by_contra! hh
  have hε := w.small.1
  have hi : ‖segment x t‖ ≤ threshold ε * ‖f.P a t (segment x t)‖ := by
    rw [threshold,add_mul,one_div]
    exact le_add_of_nonneg_of_le (by positivity) ((le_inv_mul_iff₀ hε).mpr hh.le)
  have hlt := ENat.natCast_le_natCast.mp (hv.symm.trans_le
    (w.le_number ha (w.enter hn ha hi (Relax hl w.tol.1.le))))
  exact (f.earlier ha ht).not_ge hlt

theorem transfer (hn : ν ∈ Icc 0 w.δ) (hm : f.Margin ε) (hξ : Actual f.η ξ ε)
    (hp : PastFinite (f.Run ν) (w.index ν)) {S : Evolution c}
    (hi : ∀ x s t, S x s t → f.Run ν x s t) :
    Nonincrease S (w.index ν) ∧ PastFinite S (w.index ν) ∧
    Drop S f.η (w.index ν) w.length ∧ Drop S ξ (w.index ν) w.length ∧
    LowerBound S (w.index ν) w.gain ∧ Endpoints S (w.index ν) f.η ξ w.length ε := by
  have h₁ : Nonincrease S (w.index ν) := fun _ _ _ hx => w.decrease hn _ _ _ (hi _ _ _ hx)
  have h₂ : Endpoints S (w.index ν) f.η ξ w.length ε :=
    fun _ _ hh => w.endpoints hn hm hξ _ _ ⟨hi _ _ _ hh.1,hh.2⟩
  have hd := Endpoints.drop_both w.small.1 h₁ h₂
  exact ⟨h₁,fun x hx => hp x (fun s t hs => hi x s t (hx _ _ hs)),hd.1,hd.2,
    fun B hB x s t ht hx => w.lower hn B hB x s t ht (hi _ _ _ hx),h₂⟩

end Policy

/-- A single index is fixed before any choice of actual arguments and signal.
Its degenerate case allows only the zero history at finite levels. -/
theorem persistent (h : SpectralTest .generalized f.η f.T f.M) :
    PersistentIndex f.q f.η f.T := by
  obtain ⟨ε,hε,hm⟩ := f.margin h
  obtain ⟨w⟩ := f.make hε
  obtain ⟨a,ha,hp⟩ := w.past
  let b := min a ε
  have hb : 0 < b := lt_min ha.1 hε.1
  have hb' : b ≤ a := min_le_left _ _
  have hn : b ∈ Icc 0 w.δ := ⟨hb.le,hb'.trans ha.2⟩
  have hi := hp b ⟨hb.le,hb'⟩
  have hξ : Actual f.η f.η ε := fun j =>
    ⟨f.per.measurable j,fun t => by simpa using hε.1.le⟩
  obtain ⟨hd,hf,hg,_,hl,he⟩ := w.transfer hn hm hξ hi
    (S := Solves (rhs f.q f.η)) (fun _ _ _ hx => f.exact_run hb.le hx)
  refine ⟨w.index b,w.gain,⟨⟨w.sym hn f.per,w.hom b,w.closed hn,hd,hf,w.length,
    w.length_pos,hg⟩,w.finite_values b,w.gain_pos,hl,w.static_index hn⟩,b,w.length,ε,
    hb,w.length_pos,hε.1,he,?_⟩
  intro ν hν ξ hξ
  refine ⟨f.bounded.constant_controlIVP hξ hν.1.le,fun e he => ?_⟩
  exact w.transfer hn hm (hξ.enlarge (hν.2.trans (min_le_right _ _))) hi
    (fun _ _ _ hx => f.inc_run hν.2 hξ he hx)

theorem regular (h : SpectralTest .generalized f.η f.T f.M) :
    ∃ V, PeriodicIndex f.q f.η f.T V ∧ RegularEnds (Solves (rhs f.q f.η)) V := by
  obtain ⟨V,_,hv,_,D,_,_,hD,_,he,_⟩ := f.persistent h
  exact ⟨V,hv.1,D,hD,fun _ _ hx => (he _ _ hx).1⟩

end Floquet


end CyclicDelay
