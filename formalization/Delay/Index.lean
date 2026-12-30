module

public import Delay.Move

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {d : Cut c} {a z u t ρ : ℝ}

def extendHistory (t : ℝ) (φ : History c) : Curve c :=
  ⟨Picard.heldHistory t φ, φ.continuous.comp (continuous_projIcc.comp
    (continuous_id.sub continuous_const))⟩

theorem extendHistory_segment (x : Curve c) (t : ℝ) (hu : u ∈ Icc (t-c.r) t) :
    extendHistory t (segment x t) u = x u := by
  have hw : u-t ∈ Icc (-c.r) (0:ℝ) := ⟨by linarith [hu.1],sub_nonpos.mpr hu.2⟩
  change segment x t (projIcc _ _ _ (u-t)) = _
  rw [projIcc_of_mem _ hw]
  change x (t+(u-t)) = _
  rw [add_sub_cancel]

def historySamples (η : Arguments c) (ρ t : ℝ) (φ : History c) : Set (Sample c) :=
  samples η (commonTime c t) (extendHistory t φ) (fun _ => ρ*‖φ‖)

def trimmedCount (η : Arguments c) (ρ : ℝ) : Index c :=
  fun t φ => count (historySamples η ρ t φ)

abbrev atTime (η : Arguments c) (x : Curve c) (t : ℝ) :=
  untrimmed η (commonTime c t) x

theorem history_segment (η : Arguments c) (x : Curve c) (ρ t : ℝ) :
    historySamples η ρ t (segment x t) =
      samples η (commonTime c t) x (fun _ => ρ*‖segment x t‖) := by
  ext p
  have he (hp : Valid η (commonTime c t) p) :
      extendHistory t (segment x t) p.time = x p.time :=
    extendHistory_segment _ _ ⟨(show t-c.r ≤ η.read p.row t from
      by linarith [(η.band p.row t).1]).trans hp.1,hp.2⟩
  constructor
  · rintro ⟨⟨hv,hh⟩,hs⟩
    rw [he hv] at hh
    exact ⟨⟨hv,hh⟩,hs⟩
  · rintro ⟨⟨hv,hh⟩,hs⟩
    exact ⟨⟨hv,by rw [he hv,hh]⟩,hs⟩

theorem history_zero_segment (η : Arguments c) (x : Curve c) (t : ℝ) :
    historySamples η 0 t (segment x t) = atTime η x t := by
  simp only [history_segment,zero_mul]
  rfl

/-- Reserve zero for histories whose active intervals vanish. This handles
extinction before the full window has been forgotten. -/
def score (S : Set (Sample c)) : ℕ∞ := if S.Nonempty then count S + 1 else 0

def graphIndex (η : Arguments c) : Index c :=
  fun t φ => score (historySamples η 0 t φ)

theorem graphIndex_segment (η : Arguments c) (x : Curve c) (t : ℝ) :
    graphIndex η t (segment x t) = score (atTime η x t) := by
  rw [graphIndex,history_zero_segment]

theorem NoMore.score_le {S T : Set (Sample c)} (h : NoMore S T) : score S ≤ score T := by
  by_cases hs : S.Nonempty
  · rw [score,score,ite_eq_left hs,ite_eq_left (h.active hs)]
    exact add_le_add_left h.le _
  · rw [score,ite_eq_right hs]
    exact zero_le

theorem graphIndex_nonincrease (hη : Clocks η) (hb : BoundedBy q b) (hg : Gated η q) :
    Nonincrease (Solves (rhs q η)) (graphIndex η) := by
  intro x a z hx
  rw [graphIndex_segment,graphIndex_segment]
  exact (move_common (ExactOn.mk hη hb hg hx)).score_le

theorem active_now (hi : x t ≠ 0) (η : Arguments c) : (atTime η x t).Nonempty := by
  obtain ⟨i,he⟩ := Function.ne_iff.mp hi
  exact ⟨entry x i t,(untrimmed_entry _ _ _ _ _).mpr
    ⟨⟨(common_feasible η t).valid _,le_rfl⟩,he⟩⟩

theorem active_earlier (h : ExactOn η q b x a z) (ha : a ≤ z-c.r)
    (hne : segment x z ≠ 0) : (atTime η x a).Nonempty := by
  obtain ⟨θ,hθ⟩ : ∃ θ : Window c, x (z+θ.val) ≠ 0 := by
    by_contra! hf
    exact hne (ContinuousMap.ext hf)
  have hu : a ≤ z+θ.val := by linarith [θ.property.1]
  have hv : z+θ.val ≤ z := add_le_of_nonpos_right θ.property.2
  exact (move_common (h.restrict le_rfl hu hv)).active (active_now hθ _)

/-- Constant finite count from one common cut to another, with nonzero terminal list. -/
structure Flat (η : Arguments c) (q : Coeff c) (b : Bounds) (x : Curve c) (a z : ℝ) : Prop
    extends ExactOn η q b x a z where
  active : (atTime η x z).Nonempty
  finite : count (atTime η x z) < ⊤
  eq : count (atTime η x a) = count (atTime η x z)

theorem flat_of_no_drop (h : ExactOn η q b x a z) (ha : a ≤ z-c.r)
    (hne : segment x z ≠ 0) (hf : graphIndex η z (segment x z) < ⊤)
    (he : graphIndex η a (segment x a) ≤ graphIndex η z (segment x z)) :
    Flat η q b x a z := by
  rw [graphIndex_segment,graphIndex_segment,score,score,ite_eq_left (active_earlier h ha hne)] at he
  by_cases hz : (atTime η x z).Nonempty
  · rw [ite_eq_left hz,ENat.add_le_add_iff_right (by simp)] at he
    rw [graphIndex_segment,score,ite_eq_left hz,ENat.add_lt_top] at hf
    exact ⟨h,hz,hf.1,le_antisymm he (move_common h).le⟩
  · rw [ite_eq_right hz] at he
    have := (le_add_self : (1:ℕ∞) ≤ count (atTime η x a) + 1).trans he
    simp at this

theorem Flat.along (h : Flat η q b x a z) (hd : FeasibleCut η d)
    (ha : ∀ i, a ≤ d i) (hz : ∀ i, d i ≤ z) :
    (untrimmed η d x).Nonempty ∧ count (untrimmed η d x) = count (atTime η x z) := by
  have hm := move h.toExactOn hd (common_feasible η z) hz ha (fun _ => le_rfl)
  have hn := move h.toExactOn (common_feasible η a) hd ha (fun _ => le_rfl) hz
  exact ⟨hm.active h.active,le_antisymm (hn.le.trans_eq h.eq) hm.le⟩

end Variation

end CyclicDelay
