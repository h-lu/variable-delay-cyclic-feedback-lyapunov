module

public import Delay.OrdinaryNecessary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Splice

variable {a b B D K s t T p u ε : ℝ} {x y z : Curve c} {F : Law c}


abbrev Dual (c : Cycle) := History c →L[ℝ] ℝ

theorem mod_meas (hp : 0 < p) (a : ℝ) : Measurable (toIcoMod hp a) := by
  have hm : Monotone (fun t : ℝ => (⌊(t-a)/p⌋ : ℝ)) := by
    intro s t h
    exact Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right h a) hp.le))
  simp only [show toIcoMod hp a = (fun t : ℝ => t-(⌊(t-a)/p⌋:ℝ)*p) by
    funext t; rw [toIcoMod,toIcoDiv_eq_floor,zsmul_eq_mul]]
  exact measurable_id.sub (hm.measurable.mul measurable_const)

theorem select_finite (L : Finset (Dual c)) (x : Curve c) (D : ℝ)
    (hL : ∀ l ∈ L, ‖l‖ ≤ 1) :
    ∃ g : ℝ → Dual c, (∀ w : ℝ → History c, Continuous w → Measurable (fun t => g t (w t))) ∧
      (∀ t, ‖g t‖ ≤ 1) ∧
      (∀ t, (∃ l ∈ L, D < l (segment x t)) → D < g t (segment x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,fun _ _ => measurable_const,fun _ => ?_,by simp⟩
    exact (norm_zero (E := Dual c)).le.trans zero_le_one
  | @insert l L _ ih =>
    obtain ⟨g,hg,hb,hh⟩ := ih fun m hm => hL m (Finset.mem_insert_of_mem hm)
    let f (t : ℝ) := if D < l (segment x t) then l else g t
    refine ⟨f, fun w hw => ?_,fun t => ?_,fun t ht => ?_⟩
    · have hc : MeasurableSet {t | D < l (segment x t)} :=
        (isOpen_lt continuous_const (l.continuous.comp (continuous_segment x))).measurableSet
      have he : (fun t => f t (w t)) = (fun t => if D < l (segment x t) then l (w t)
          else g t (w t)) := by funext t; unfold f; split <;> rfl
      rw [he]
      exact Measurable.ite hc (l.continuous.comp hw).measurable (hg w hw)
    · unfold f
      split
      · exact hL l (Finset.mem_insert_self _ _)
      exact hb t
    unfold f
    split
    · assumption
    next hn =>
      apply hh
      obtain ⟨m,hm,h⟩ := ht
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact False.elim (hn h)
      exact ⟨m,hm,h⟩

theorem duals (h : ∀ t ∈ Icc a b, D < ‖segment x t‖) (hp : 0 < D) :
    ∃ g : ℝ → Dual c, (∀ w : ℝ → History c, Continuous w → Measurable (fun t => g t (w t))) ∧
      (∀ t, ‖g t‖ ≤ 1) ∧ (∀ t ∈ Icc a b, D < g t (segment x t)) := by
  let I := {l : Dual c // ‖l‖ ≤ 1}
  let V (i : I) := {t | D < i.val (segment x t)}
  have he (i : I) : IsOpen (V i) :=
    isOpen_lt continuous_const (i.val.continuous.comp (continuous_segment x))
  have hc : Icc a b ⊆ ⋃ i, V i := by
    intro t ht
    obtain ⟨l,hn,hl⟩ := exists_dual_vector ℝ (segment x t) (hp.trans (h t ht)).ne'
    apply mem_iUnion.mpr
    refine ⟨⟨l,hn.le⟩,?_⟩
    change D < l _
    rw [hl]; exact h t ht
  obtain ⟨A,hA⟩ := isCompact_Icc.elim_finite_subcover V he hc
  obtain ⟨g,hg,hb,hh⟩ := select_finite (A.image Subtype.val) x D (by
    intro l hl; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl; exact i.property)
  refine ⟨g,hg,hb,fun t ht => hh t ?_⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hA ht)
  exact ⟨i.val,Finset.mem_image_of_mem _ hi,hu⟩

end Splice

end CyclicDelay
