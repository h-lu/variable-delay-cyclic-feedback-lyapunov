module

public import Delay.Cuts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

variable {η : Arguments c} {x : Curve c} {d e : Cut c} {w : ℝ → ℝ} {T : Set (Sample c)}
  {ι : Type} {l : Filter ι} {D : ι → Cut c}

def clamped (η : Arguments c) (d : Cut c) (p : Sample c) : ℝ :=
  min (d p.row) (max (lowerTime η d p.row) p.time)

def project (η : Arguments c) (d : Cut c) (x : Curve c) (p : Sample c) : Sample c :=
  entry x p.row (clamped η d p)

theorem clamped_mem (hd : FeasibleCut η d) (p : Sample c) :
    clamped η d p ∈ Icc (lowerTime η d p.row) (d p.row) :=
  ⟨le_min (hd.valid _) (le_max_left _ _),min_le_left _ _⟩

theorem clamped_eq {p : Sample c} (h : Valid η d p) : clamped η d p = p.time := by
  rw [clamped,max_eq_right h.1,min_eq_right h.2]

theorem clamped_old {p : Sample c} (hη : Clocks η) (h : Valid η e p) (hle : d ≤ e) :
    clamped η d p = min (d p.row) p.time := by
  rw [clamped,max_eq_right ((lowerTime_mono hη hle _).trans h.1)]

theorem project_order (η : Arguments c) (d : Cut c) (x : Curve c) {p q : Sample c}
    (h : p.loc ≤ q.loc) : (project η d x p).loc ≤ (project η d x q).loc := by
  rw [loc_le] at h ⊢
  rcases h with hi|⟨hi,ht⟩
  · exact .inl hi
  · refine .inr ⟨hi, ?_⟩
    change clamped η d p ≤ clamped η d q
    rw [clamped,clamped,hi]
    exact min_le_min le_rfl (max_le_max le_rfl ht)

theorem clamped_tendsto {p : Sample c} (hη : Clocks η) (h : Valid η e p)
    (he : ∀ i, Tendsto (fun v => D v i) l (𝓝 (e i))) :
    Tendsto (fun v => clamped η (D v) p) l (𝓝 p.time) := by
  have hl := (hη p.row).1.continuousAt.tendsto.comp (he (receiver p.row))
  have hlim : Tendsto (fun v => clamped η (D v) p) l (𝓝 (clamped η e p)) :=
    (he _).min (hl.max tendsto_const_nhds)
  rwa [clamped_eq h] at hlim

theorem sample_persists {p : Sample c} (hη : Clocks η) (hw : Continuous w)
    (hw' : ∀ t, 0 ≤ w t) (h : p ∈ samples η e x w)
    (he : ∀ i, Tendsto (fun v => D v i) l (𝓝 (e i))) (hd : ∀ᶠ v in l, FeasibleCut η (D v)) :
    ∀ᶠ v in l, project η (D v) x p ∈ samples η (D v) x w ∧
      0 < (project η (D v) x p).value * p.value := by
  have ht := clamped_tendsto hη h.1.1 he
  have hc : Continuous (fun t => x t p.row) := (continuous_apply _).comp x.continuous
  have hx : Tendsto (fun v => x (clamped η (D v) p) p.row) l (𝓝 p.value) := by
    have h' := hc.continuousAt.tendsto.comp ht
    rwa [h.1.2]
  have hp : 0 < p.value * p.value := mul_self_pos.mpr
    (abs_pos.mp ((hw' _).trans_lt h.2))
  filter_upwards [hd,(hw.continuousAt.tendsto.comp ht).eventually_lt hx.abs h.2,
    (hx.mul_const _).eventually_const_lt hp] with v hv hwv hpv
  exact ⟨⟨⟨clamped_mem hv p,rfl⟩,hwv⟩,hpv⟩

theorem pins_persist (hη : Clocks η) (hw : Continuous w)
    (hw' : ∀ t, 0 ≤ w t) (hT : T.Finite) (hs : T ⊆ samples η e x w)
    (he : ∀ i, Tendsto (fun v => D v i) l (𝓝 (e i))) (hd : ∀ᶠ v in l, FeasibleCut η (D v)) :
    ∀ᶠ v in l, (project η (D v) x '' T) ⊆ samples η (D v) x w ∧
      count T ≤ count (project η (D v) x '' T) := by
  have h' := hT.eventually_all.mpr fun p hp => sample_persists hη hw hw' (hs hp) he hd
  filter_upwards [h'] with v hv
  refine ⟨image_subset_iff.mpr fun p hp => (hv _ hp).1, count_compare fun n _ h => ?_⟩
  exact h.pull (project η (D v) x) (mapsTo_image _ _) (fun p hp => (hv _ hp).2)
    (fun _ _ _ _ hle => project_order _ _ _ hle)

end Variation

end CyclicDelay
