module

public import Delay.AlignedEstimate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z u s t v : ℝ} {i : Row c}

theorem left_boundary {E : Type} [TopologicalSpace E] [T1Space E] [Zero E] {f : ℝ → E}
    (hc : Continuous f) (hu : u ≤ s) (hn : f u ≠ 0) (hs : f s = 0) :
    ∃ v ∈ Icc u s, f v = 0 ∧ ∃ᶠ r in 𝓝[<] v, f r ≠ 0 := by
  let A := {r | r ≤ s ∧ f r ≠ 0}
  have hx : u ∈ A := ⟨hu,hn⟩
  have hb : BddAbove A := ⟨s,fun _ ht => ht.1⟩
  let v := sSup A
  have hv : v ≤ s := csSup_le ⟨u,hx⟩ fun _ ht => ht.1
  have he : f v = 0 := by
    by_contra he'
    have hl : v < s := hv.lt_of_ne fun h => he' (by rw [h,hs])
    have hg : ∀ᶠ r in 𝓝[>] v, f r ≠ 0 :=
      (hc.continuousAt.eventually_ne he').filter_mono nhdsWithin_le_nhds
    obtain ⟨r,hr,hr₁,hr₂⟩ := (hg.and (Ioo_mem_nhdsGT hl)).exists
    exact hr₁.not_ge (le_csSup hb (show r ∈ A from ⟨hr₂.le,hr⟩))
  refine ⟨v,⟨le_csSup hb hx,hv⟩,he,?_⟩
  intro hh
  obtain ⟨w,hw,hg⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hh
  obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨u,hx⟩) hw
  have hv' : r < v := (le_csSup hb hr).lt_of_ne fun h => hr.2 (by rw [h,he])
  exact hg ⟨hr'.le,hv'⟩ hr.2

namespace Variation

variable {S : Set (Sample c)} {d : Cut c}

theorem shade_abs (k : ℤ) : |shade k| = 1 := by
  rcases shade_sign k with h|h <;> simp [h]

theorem weak_left_sign (hf : count S < ⊤) (hu : u < s)
    (hs : ∀ r ∈ Ioo u s, x r i ≠ 0 → entry x i r ∈ S) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ r in 𝓝[<] s, σ*x r i ≤ 0 := by
  obtain ⟨n,_,_,ℓ,hℓ⟩ := count_spec hf
  let A := {r | r ∈ Ioo u s ∧ x r i ≠ 0}
  by_cases he : A.Nonempty
  · obtain ⟨r,hr⟩ := he
    let J := (fun t => ℓ (entry x i t)) '' A
    have hb : BddAbove J := by
      refine ⟨ℓ (entry x i r) + (n:ℤ),?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact hℓ.width _ (hs _ hr.1 hr.2) _ (hs _ ht.1 ht.2)
    have hn : J.Nonempty := ⟨_,r,hr,rfl⟩
    obtain ⟨w,hw,hw'⟩ := Int.csSup_mem hn hb
    refine ⟨-shade (sSup J),by rw [abs_neg,shade_abs],?_⟩
    filter_upwards [Ioo_mem_nhdsLT hw.1.2] with v hv
    by_cases hx : x v i = 0
    · simp [hx]
    have hv' : v ∈ A := ⟨⟨hw.1.1.trans hv.1,hv.2⟩,hx⟩
    have hm := hs _ hv'.1 hx
    have he' : ℓ (entry x i v) = sSup J := le_antisymm
      (le_csSup hb (mem_image_of_mem _ hv')) (hw' ▸
        hℓ.order _ (hs _ hw.1 hw.2) _ hm (loc_le.mpr (.inr ⟨rfl,hv.1.le⟩)))
    rw [neg_mul,← he']
    exact neg_nonpos.mpr (hℓ.sign _ hm).le
  · refine ⟨1,abs_one,?_⟩
    filter_upwards [Ioo_mem_nhdsLT hu] with r hr
    have hz : x r i = 0 := by_contra fun hn => he ⟨r,hr,hn⟩
    simp [hz]

theorem aligned_active (hl : (untrimmed η (aligned η s) x).Nonempty)
    (hs : alignedVector η x s = 0) :
    ∃ u ∈ Icc (circuit η s) s, x u (first c) ≠ 0 := by
  obtain ⟨p,hp⟩ := hl
  have ht := hp.1.1
  have hn : x p.time p.row ≠ 0 := by rw [← hp.1.2]; exact abs_pos.mp hp.2
  by_cases he : p.row = first c
  · unfold Valid at ht
    rw [he,lower_aligned_first,aligned_first] at ht
    exact ⟨p.time,ht,he ▸ hn⟩
  · unfold Valid at ht
    rw [lower_aligned _ _ he] at ht
    have he' := le_antisymm ht.2 ht.1
    rw [he'] at hn
    exact False.elim (hn (congrFun hs p.row))

theorem Flat.aligned_active (h : Flat η q b x a z) (ha : a ≤ circuit η s) (hs : s ≤ z)
    (hz : alignedVector η x s = 0) :
    ∃ u ∈ Icc (circuit η s) s, x u (first c) ≠ 0 :=
  Variation.aligned_active (h.along (aligned_feasible η s) (fun i => ha.trans (aligned_band _ _ i).1)
    (fun i => (aligned_band _ _ i).2.trans hs)).1 hz

theorem Flat.gap (h : Flat η q b x a z) (ha : a ≤ circuit η s) (hs : s ≤ z)
    (hz : alignedVector η x s = 0) : circuit η s < s := by
  obtain ⟨u,hu,hn⟩ := h.aligned_active ha hs hz
  exact hu.1.trans_lt (hu.2.lt_of_ne fun he => hn (he.symm ▸
    (show x s (first c) = 0 from congrFun hz (first c))))

theorem Flat.input_left (h : Flat η q b x a z) (ha : a < circuit η s)
    (hs : s ≤ z) (hw : circuit η s < s) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ r in 𝓝[<] (circuit η s), σ*x r (first c) ≤ 0 := by
  have hc := h.clocks.circuit_cont.continuousAt.eventually_const_lt ha
  have hc' : ∀ᶠ t in 𝓝[<] s, a < circuit η t := hc.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht₁,ht₂⟩ := (hc'.and (Ioo_mem_nhdsLT hw)).exists
  have hfin := (h.along (aligned_feasible η t)
    (fun i => ht.le.trans (aligned_band _ _ i).1)
    (fun i => (aligned_band _ _ i).2.trans (ht₂.le.trans hs))).2.trans_lt h.finite
  apply weak_left_sign hfin (h.clocks.circuit_strict ht₂)
  intro r hr hn
  rw [untrimmed_entry,lower_aligned_first,aligned_first]
  exact ⟨⟨hr.1.le,hr.2.le.trans ht₁.le⟩,hn⟩

end Variation

end CyclicDelay
