module

public import Delay.Barrier

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

/-- Keep the zero-list assertion alongside the count. -/
structure NoMore (S T : Set (Sample c)) : Prop where
  le : count S ≤ count T
  active : S.Nonempty → T.Nonempty

variable {R S T : Set (Sample c)}

theorem NoMore.subset (h : S ⊆ T) : NoMore S T :=
  ⟨count_mono h,fun hs => hs.mono h⟩

theorem NoMore.trans (h : NoMore R S) (g : NoMore S T) : NoMore R T :=
  ⟨h.le.trans g.le,fun r => g.active (h.active r)⟩

theorem NoMore.of_finite (h : ∀ A : Set (Sample c), A.Finite → A ⊆ S → NoMore A T) :
    NoMore S T := by
  refine ⟨count_finite_test _ (fun A hA hs => (h A hA hs).le),?_⟩
  rintro ⟨p,hp⟩
  exact (h {p} (finite_singleton p) (singleton_subset_iff.mpr hp)).active (singleton_nonempty p)

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {d e : Cut c} {a z u ε : ℝ} {w : ℝ → ℝ}

theorem noMore_closed (hη : Clocks η) (hw : Continuous w)
    (hw' : ∀ t, 0 ≤ w t) (hd : FeasibleCut η d) (he : FeasibleCut η e) (x : Curve c)
    (T : Set (Sample c)) : IsClosed {u | NoMore (samples η (advance d e u) x w) T} := by
  apply isClosed_iff_frequently.mpr
  intro u hu
  apply NoMore.of_finite
  intro A hA hs
  obtain ⟨v,hv,hsub,hc⟩ := (hu.and_eventually (pins_persist (D := advance d e)
    hη hw hw' hA hs (fun i => (advance_continuous d e i).continuousAt.tendsto)
    (Eventually.of_forall (hd.advance he hη)))).exists
  exact NoMore.trans ⟨hc,fun ha => ha.image _⟩ ((NoMore.subset hsub).trans hv)

theorem extend_noMore (hη : Clocks η) (hd : FeasibleCut η d) (he : d ≤ e)
    (hw : ∀ u, 0 ≤ w u) (hz : ∀ i, ∃ p, ExtendsRow η d x w i (e i) p) :
    NoMore (samples η e x w) (samples η d x w) := by
  refine ⟨extend_count hη hd he hw hz,?_⟩
  rintro ⟨p,hp⟩
  choose f hf using hz
  exact ⟨_,(extend_map hη hd he hw hf p hp).1.kept⟩

theorem barrier_right (h : ExactOn η q b x a z) (hε : 0 < ε)
    (hd : FeasibleCut η d) (he : FeasibleCut η e)
    (hde : d ≤ e) (ha : ∀ i, a ≤ d i) (hz : ∀ i, e i ≤ z) (u : ℝ) :
    ∀ᶠ v in 𝓝[>] u, NoMore (samples η (advance d e v) x (barrier b ε))
      (samples η (advance d e u) x (barrier b ε)) := by
  have hc := hd.advance he h.clocks u
  have hr (i : Row c) :
      ∀ᶠ v in 𝓝 u, ∃ p, ExtendsRow η (advance d e u) x (barrier b ε) i (advance d e v i) p := by
    obtain ⟨p,hp⟩ := barrier_row h hε hc ((ha i).trans (le_advance hde u i))
    have ht := (advance_continuous d e i).continuousAt (x := u) |>.tendsto
    filter_upwards [ht.eventually (eventual_interval hp)] with v hv
    refine ⟨p,fun t htv hlt => ?_⟩
    exact hv t (Icc_subset_uIcc htv) htv.1
      (htv.2.trans ((advance_le d e v i).trans (hz i))) hlt
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_all.mpr hr)]
    with v hv hh
  exact extend_noMore h.clocks hc (advance_mono d e (le_of_lt hv))
    (fun t => (barrier_pos _ hε t).le) hh

theorem move_barrier (h : ExactOn η q b x a z) (hε : 0 < ε)
    (hd : FeasibleCut η d) (he : FeasibleCut η e)
    (hde : d ≤ e) (ha : ∀ i, a ≤ d i) (hz : ∀ i, e i ≤ z) :
    NoMore (samples η e x (barrier b ε)) (samples η d x (barrier b ε)) := by
  let S := {u | NoMore (samples η (advance d e u) x (barrier b ε)) (samples η d x (barrier b ε))}
  have hs : IsClosed S := noMore_closed h.clocks (barrier_cont b ε)
    (fun t => (barrier_pos _ hε t).le) hd he x _
  have hinit : a ∈ S := by
    simp only [S,mem_ofPred_eq,advance_left hde ha]
    exact NoMore.subset (Subset.rfl)
  have hh : Icc a z ⊆ S := by
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hinit
    intro u hu
    exact (barrier_right h hε hd he hde ha hz u).mono fun v hv => hv.trans hu.1
  have := hh (right_mem_Icc.mpr h.sol.1)
  simpa only [S,mem_ofPred_eq,advance_right d hz] using this

theorem eventually_retained (b : Bounds) (hT : T.Finite) (hs : T ⊆ untrimmed η d x) :
    ∀ᶠ ε in 𝓝 (0:ℝ), T ⊆ samples η d x (barrier b ε) := by
  have hh (p : Sample c) (hp : p ∈ T) :
      ∀ᶠ ε in 𝓝 (0:ℝ), p ∈ samples η d x (barrier b ε) := by
    have he : Continuous (fun ε => barrier b ε p.time) := continuous_id.mul continuous_const
    have h₀ : barrier b 0 p.time < |p.value| := by
      rw [barrier,zero_mul]; exact (hs hp).2
    filter_upwards [he.continuousAt.eventually_lt continuousAt_const h₀] with ε hε
    exact ⟨(hs hp).1,hε⟩
  exact hT.eventually_all.mpr hh

/-- Sign count under any feasible componentwise advance on the original solution.
The proof passes through strictly positive thresholds and does not assume any
variation, differentiability, or Lipschitz bound on the incoming histories. -/
theorem move (h : ExactOn η q b x a z) (hd : FeasibleCut η d) (he : FeasibleCut η e)
    (hde : d ≤ e) (ha : ∀ i, a ≤ d i) (hz : ∀ i, e i ≤ z) :
    NoMore (untrimmed η e x) (untrimmed η d x) := by
  apply NoMore.of_finite
  intro A hA hs
  obtain ⟨ε,hε,hε'⟩ := (eventually_retained b hA hs).exists_gt
  refine (NoMore.subset hε').trans ((move_barrier h hε hd he hde ha hz).trans ?_)
  exact NoMore.subset fun p hp => ⟨hp.1,(barrier_pos _ hε _).trans hp.2⟩

theorem move_common (h : ExactOn η q b x a z) :
    NoMore (untrimmed η (commonTime c z) x) (untrimmed η (commonTime c a) x) :=
  move h (common_feasible _ _) (common_feasible _ _) (fun _ => h.sol.1)
    (fun _ => le_rfl) (fun _ => le_rfl)

end Variation

end CyclicDelay
