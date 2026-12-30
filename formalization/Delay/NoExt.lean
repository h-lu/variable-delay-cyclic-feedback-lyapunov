module

public import Delay.Graph

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {i : Row c} {a z u t : ℝ}

theorem cycle_all {P : Row c → Prop} (h : ∀ i, P i → P (sender i)) (hi : P i) :
    ∀ j, P j := by
  have hf := row_reverse (P := fun k => P k → P (first c))
    (fun hp => by simpa only [(successor_last _).1] using h _ hp)
    (fun k _ hk hp => hk (h k hp)) i hi
  exact row_induction hf fun j _ => h j

theorem aligned_fixed (hf : ∀ j, η.read j t = t) (i : Row c) : aligned η t i = t :=
  row_induction (P := fun j => aligned η t j = t) rfl
    (fun j hj he => by rw [aligned_succ _ _ hj,he,hf]) i

theorem circuit_fixed (hf : ∀ j, η.read j t = t) : circuit η t = t := by
  rw [← aligned_last,aligned_fixed hf,hf]

theorem gap_row (ht : circuit η t < t) : ∃ i, η.read i t < t := by
  by_contra! h
  exact ht.ne (circuit_fixed fun j => le_antisymm (sub_nonpos.mp (η.band _ _).2) (h j))

def Active (η : Arguments c) (x : Curve c) (t : ℝ) :=
  (Variation.atTime η x t).Nonempty

theorem active_iff : Active η x t ↔ ∃ i u, u ∈ Icc (η.read i t) t ∧ x u i ≠ 0 := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.row,p.time,hp.1.1,by rw [← hp.1.2]; exact abs_pos.mp hp.2⟩
  · rintro ⟨j,v,hv,he⟩
    exact ⟨_,(Variation.untrimmed_entry η _ x j v).mpr ⟨hv,he⟩⟩

theorem inactive_iff : ¬ Active η x t ↔ ∀ i u, u ∈ Icc (η.read i t) t → x u i = 0 := by
  simp only [active_iff,not_exists,not_and,not_not]

theorem active_open (hη : Clocks η) (x : Curve c) : IsOpen {t | Active η x t} := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  obtain ⟨i,u,hu,hn⟩ := active_iff.mp hs
  let F (r : ℝ) := min r (max (η.read i r) u)
  have hc : Continuous F := continuous_id.min ((hη i).1.max continuous_const)
  have hv : x (F s) i ≠ 0 := by
    simp only [F,max_eq_right hu.1,min_eq_right hu.2,hn,ne_eq,not_false_eq_true]
  filter_upwards [((continuous_coord x i).comp hc).continuousAt.eventually_ne hv] with t ht
  exact active_iff.mpr ⟨i,F t,⟨le_min (sub_nonpos.mp (η.band _ _).2) (le_max_left _ _),
    min_le_left _ _⟩,ht⟩

def Silent (x : Curve c) (t : ℝ) (i : Row c) := ∀ᶠ r in 𝓝[<] t, x r i = 0

def SilentBefore (η : Arguments c) (x : Curve c) (t : ℝ) (i : Row c) :=
  ∀ᶠ r in 𝓝[<] t, ∀ v ∈ Icc (η.read i r) r, x v i = 0

theorem SilentBefore.silent (h : SilentBefore η x t i) : Silent x t i :=
  h.mono fun r hr => hr r ⟨sub_nonpos.mp (η.band _ _).2,le_rfl⟩

theorem ExactOn.continue_zero (h : ExactOn η q b x a z) (ha : a < t) (ht : t ≤ z)
    (hz : ¬ Active η x t) (hs : Silent x t i)
    (hp : ∀ᶠ r in 𝓝[<] t, i.val ≠ 0 → lag η i r = 0 → x r (previous i) = 0) :
    SilentBefore η x t (sender i) := by
  have hh : ∀ᶠ r in 𝓝[<] t, a < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)
  obtain ⟨u,hu,hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (hh.and (hs.and hp))
  have h₁ := (hsub ⟨le_rfl,hu⟩).1
  have hd (v) (hv : v ∈ Ioo u t) : drive η x i v = 0 := by
    by_contra hn
    obtain ⟨σ,_,he⟩ := orient (drive η x i v)
    apply h.zero_forces h₁.le ht i σ
    · exact fun r hr => (hsub (Ioo_subset_Ico_self hr)).2.1
    · intro r hr hi hl
      rw [(hsub (Ioo_subset_Ico_self hr)).2.2 hi hl,mul_zero]
    · exact ⟨v,hv,he.symm ▸ abs_pos.mpr hn⟩
  filter_upwards [Ioo_mem_nhdsLT hu] with r hr
  intro v hv
  rcases lt_or_ge v (η.read (sender i) t) with hv'|hv'
  · obtain ⟨w,hw⟩ := h.clocks.onto (sender i) v
    have hw₁ := (h.clocks (sender i)).2.le_iff_le.mp (hv.1.trans_eq hw.symm)
    have hw₂ := (h.clocks (sender i)).2.lt_iff_lt.mp (hw.trans_lt hv')
    exact hw ▸ (drive_eq_zero.mp (hd w ⟨hr.1.trans_le hw₁,hw₂⟩))
  · exact inactive_iff.mp hz _ _ ⟨hv',hv.2.trans hr.2.le⟩

theorem ExactOn.gap_inactive_left (h : ExactOn η q b x a z) (ha : a < t) (ht : t ≤ z)
    (hz : ¬ Active η x t) (hg : circuit η t < t) :
    ∀ᶠ r in 𝓝[<] t, ¬ Active η x r := by
  obtain ⟨i,hi⟩ := gap_row hg
  have hi' : Silent x t i := by
    filter_upwards [Ioo_mem_nhdsLT hi] with r hr
    exact inactive_iff.mp hz i _ (Ioo_subset_Icc_self hr)
  have hj : Silent x t (sender i) := by
    apply SilentBefore.silent (η := η)
    apply h.continue_zero ha ht hz hi'
    have hn : lag η i t ≠ 0 := (sub_pos.mpr hi).ne'
    filter_upwards [((h.clocks.lag_continuous i).continuousAt.eventually_ne hn).filter_mono
      nhdsWithin_le_nhds] with r hr using fun _ hl => (hr hl).elim
  let P (j : Row c) := Silent x t j ∧ Silent x t (receiver j)
  have hstart : P (sender i) := ⟨hj,by rwa [receiver_sender]⟩
  have hnext (j) (h' : P j) : SilentBefore η x t (sender j) := by
    apply h.continue_zero ha ht hz h'.1
    filter_upwards [h'.2] with r hr
    intro hj _
    rwa [receiver,ite_eq_right hj] at hr
  have hall := cycle_all (P := P) (fun j h' =>
    ⟨(hnext j h').silent,by rw [receiver_sender]; exact h'.1⟩) hstart
  have hlt (j : Row c) : SilentBefore η x t j := by
    simpa only [sender_receiver] using hnext (receiver j) (hall _)
  filter_upwards [eventually_all.mpr hlt] with r hr
  exact inactive_iff.mpr hr

end CyclicDelay
