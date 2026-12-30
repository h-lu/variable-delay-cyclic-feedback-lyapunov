module

public import Delay.CountSlots

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

namespace Moment
variable {η : Arguments c} {t v z y : ℝ} {x : Curve c} {n : ℕ} {i : Row c}

def window (η : Arguments c) (t : ℝ) (i : Row c) (z : ℝ) : Window c :=
  projIcc (-c.r) 0 (neg_nonpos.mpr c.hr.le) (-(1-z)*lag η i t)

def rows (η : Arguments c) (t : ℝ) (φ : History c) : Rows c :=
  fun i => ⟨fun z => φ (window η t i z) i,(continuous_apply i).comp
    (φ.continuous.comp (continuous_projIcc.comp
      ((continuous_const.sub continuous_id).neg.mul continuous_const)))⟩

def date (η : Arguments c) (t : ℝ) (i : Row c) (z : ℝ) :=
  t + -(1-z)*lag η i t

theorem monotone_date (η : Arguments c) (t : ℝ) (i : Row c) : Monotone (date η t i) :=
  fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (neg_le_neg (sub_le_sub_left h 1)) (lag_range η i t).1)

theorem date_mem (η : Arguments c) (t : ℝ) (i : Row c) (hz : z ∈ Icc (0:ℝ) 1) :
    date η t i z ∈ Icc (η.read i t) t := by
  have ho := monotone_date η t i
  have he : date η t i 0 = η.read i t := by unfold date lag; ring
  have hf : date η t i 1 = t := by simp [date]
  exact ⟨he.symm.trans_le (ho hz.1),(ho hz.2).trans_eq hf⟩

theorem date_onto (hv : v ∈ Icc (η.read i t) t) :
    ∃ z ∈ Icc (0:ℝ) 1, date η t i z = v := by
  have he : date η t i 0 = η.read i t := by unfold date lag; ring
  have hf : date η t i 1 = t := by simp [date]
  exact intermediate_value_Icc zero_le_one
    (show Continuous (date η t i) by unfold date; fun_prop).continuousOn (by rwa [he,hf])

theorem rows_segment (η : Arguments c) (t : ℝ) (x : Curve c) (i : Row c)
    (hz : z ∈ Icc (0:ℝ) 1) : rows η t (segment x t) i z = x (date η t i z) i := by
  have h := date_mem η t i hz
  have hh : -(1-z)*lag η i t ∈ Icc (-c.r) 0 := by
    unfold date at h
    exact ⟨by linarith [h.1,(η.band i t).1],by linarith [h.2]⟩
  change x (t+(window η t i z).val) i = _
  rw [window,projIcc_of_mem _ hh]; rfl

theorem live (hh : Active η x t) : Live (rows η t (segment x t)) := by
  obtain ⟨i,v,hv,he⟩ := active_iff.mp hh
  obtain ⟨z,hz,rfl⟩ := date_onto hv
  rw [← rows_segment η t x i hz] at he
  rw [← closure_Ioo zero_ne_one] at hz
  obtain ⟨u,hu,hn⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
    ((rows η t (segment x t) i).continuous.continuousAt.eventually_ne he)).exists
  exact ⟨i,u,hu,hn⟩

theorem row_width (ha : Active η x t) (h : Colorable n (atTime η x t)) :
    width (rows η t (segment x t)) n := by
  obtain ⟨ℓ,hl⟩ := h
  let S := ℓ '' atTime η x t
  have hs := ha.image ℓ
  have hb : BddBelow S := by
    obtain ⟨q,hq⟩ := ha
    refine ⟨ℓ q-n,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact sub_le_iff_le_add.mpr (hl.width _ hp _ hq)
  obtain ⟨p,hp,he⟩ := Int.csInf_mem hs hb
  let r (i : Row c) (z : ℝ) := entry x i (date η t i z)
  have hr (i : Row c) (z : ℝ) (hz : Mark (rows η t (segment x t)) i z) :
      r i z ∈ atTime η x t := by
    apply (untrimmed_entry _ _ _ _ _).mpr
    exact ⟨date_mem _ _ _ (Ioo_subset_Icc_self hz.1),
      by rw [← rows_segment _ _ _ _ (Ioo_subset_Icc_self hz.1)]; exact hz.2⟩
  refine ⟨ℓ p,fun i z => ℓ (r i z),?_,?_,?_⟩
  · intro i z hz
    rw [rows_segment _ _ _ _ (Ioo_subset_Icc_self hz.1)]
    exact hl.sign _ (hr _ _ hz)
  · intro i z hz j u hu hzu
    apply hl.order _ (hr _ _ hz) _ (hr _ _ hu)
    rcases pos_le hz.1 hu.1 hzu with hi|⟨rfl,hi⟩
    · exact loc_le.mpr (Or.inl hi)
    exact loc_le.mpr (Or.inr ⟨rfl,monotone_date _ _ _ hi⟩)
  · intro i z hz
    exact ⟨he.trans_le (csInf_le hb (mem_image_of_mem _ (hr _ _ hz))),
      hl.width _ hp _ (hr _ _ hz)⟩

theorem detects_history (ha : Active η x t) (h : count (atTime η x t) ≤ (n:ℕ∞)) :
    ∃ k < rankAt η n, power (rows η t (segment x t)) k ≠ 0 := by
  obtain ⟨k,hk,hh⟩ := detects (live ha) (row_width ha (rank_bound h))
  exact ⟨k,by have := rank_positive η n; omega,hh⟩

end Moment


end CyclicDelay
