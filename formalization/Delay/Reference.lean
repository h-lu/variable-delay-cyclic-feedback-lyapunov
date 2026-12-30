module

public import Delay.Tri

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


theorem RateEq.change {a z : ℝ} {f g u v : ℝ → ℝ} (h : RateEq a z f u)
    (ha : a ≤ z) (he : EqOn f g (Icc a z)) (he' : EqOn u v (Icc a z)) : RateEq a z g v := by
  refine ⟨h.ac.congr (by rwa [uIcc_of_le ha]),?_⟩
  filter_upwards [h.rate] with r hr
  intro ht
  rw [← he' (Ioo_subset_Icc_self ht)]
  exact (hr ht).congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))

namespace Chain

variable {A : Tri} {n i : ℕ} {φ : ℝ → ℝ → ℝ} {K a z L s t : ℝ}
  {x v : Vec}

theorem Motion.comparison (h : Motion A n a z v) (hb : Band A n K φ)
    (h₀ : ∀ i < n, v i a = 1) (ht : t ∈ Icc a z)
    (hv : ∀ r ∈ Ioo a t, ∀ i ≤ n, 0 ≤ v i r) (hi : i < n) :
    1 ≤ v i t * Real.exp (K*(t-a)) := by
  have he : RateEq a t (fun r => Real.exp (K*(r-a))) (fun r => Real.exp (K*(r-a))*K) := by
    refine ⟨(Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn.absolutelyContinuousOnInterval,?_⟩
    exact Eventually.of_forall fun r _ => by
      simpa only [mul_one] using (((hasDerivAt_id' r).sub_const a).const_mul K).exp
  have hg := ((h.row _ hi).restrict le_rfl ht.1 ht.2).mul he
  have hinit : v i a*Real.exp (K*(a-a)) = 1 := by simp [h₀ i hi]
  rw [← hinit]
  apply hg.mono ht.1
  filter_upwards [hb.ae hi] with u hu
  intro ht'
  have h₁ := mul_nonneg (show 0 ≤ A.diag i u + K by linarith [(abs_le.mp hu.1).1]) (hv u ht' i hi.le)
  have h₂ := mul_nonneg hu.2.1.1 (hv u ht' (i-1) (by omega))
  have h₃ := mul_nonneg hu.2.2.1 (hv u ht' (i+1) hi)
  have hp := mul_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) (Real.exp_pos (K*(u-a))).le
  unfold Tri.eval
  linarith only [hp]

theorem Motion.positive (h : Motion A n a z v) (hb : Band A n K φ)
    (h₀ : ∀ i < n, v i a = 1) (he : ∀ r, v n r = 0) (ht : t ∈ Icc a z)
    (hi : i < n) : 0 < v i t := by
  let S := ⋃ j : Fin n, {r : ℝ | v j.val r ≤ 0}
  have hc : IsClosed S := isClosed_iUnion_of_finite fun j =>
    isClosed_le (h.cont _ j.isLt.le) continuous_const
  by_contra! hn
  have hm : (Icc a z ∩ S).Nonempty := ⟨t,ht,mem_iUnion.mpr ⟨⟨i,hi⟩,hn⟩⟩
  obtain ⟨w,⟨hw,hw'⟩,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn hm
    continuous_id.continuousOn
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw'
  have hv (r) (hr : r ∈ Ioo a w) (k) (hk : k ≤ n) : 0 ≤ v k r := by
    rcases hk.lt_or_eq with h'|h'
    · by_contra! he'
      exact hr.2.not_ge (hmin (a := r) ⟨⟨hr.1.le,hr.2.le.trans hw.2⟩,mem_iUnion.mpr
        ⟨⟨k,h'⟩,he'.le⟩⟩)
    · rw [h',he]
  exact (zero_lt_one.trans_le (h.comparison hb h₀ hw hv j.isLt)).not_ge
    (mul_nonpos_of_nonpos_of_nonneg hj (Real.exp_pos _).le)

/-- A single bound for division by a reference and multiplication by it. -/
def refSize (K L : ℝ) := 2 * Real.exp (2*(3*K)*L)

theorem ref_one (hk : 0 ≤ K) (hl : 0 ≤ L) : 1 ≤ refSize K L :=
  (Real.one_le_exp_iff.mpr (show 0 ≤ 2*(3*K)*L by positivity)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))

structure Reference (A : Tri) (n : ℕ) (a z V : ℝ) (v : Vec) : Prop
    extends Motion A n a z v where
  one : 1 ≤ V
  stop : ∀ t, v n t = 0
  bounds : ∀ i < n, ∀ t, v i t ∈ Icc V⁻¹ V

theorem Motion.clamp (h : Motion A n a z v) :
    Motion A n a z (fun i t => v i (max a (min z t))) := by
  have he (t) (ht : t ∈ Icc a z) : max a (min z t) = t := by
    rw [min_eq_right ht.2,max_eq_right ht.1]
  refine ⟨h.time,fun i hi => (h.cont _ hi).comp
    (continuous_const.max (continuous_const.min continuous_id)),?_⟩
  intro i hi
  apply (h.row _ hi).change h.time
  · intro t ht
    simp only [he t ht]
  · intro t ht
    simp only [Tri.eval,he t ht]

theorem Band.reference (hb : Band A n K φ) (hn : n ≤ c.m)
    (ha : a ≤ z) (hl : z-a ≤ L) :
    ∃ v, Reference A n a z (refSize K L) v := by
  let H : History c := ContinuousMap.const _ (fun _ => (1:ℝ))
  have hh : ‖H‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro θ
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact (norm_one (α := ℝ)).le
  obtain ⟨y,hy,hs⟩ := (hb.aux_bounds c).exists_forward a H
  let x := padCurve n y
  have hbase : Motion A n a z x := aux_motion hn (hs _ ha)
  have h₀ (i) (hi : i < n) : x i a = 1 := by
    rw [show x i a = pad n (y a) i from rfl,pad_at hn hi,← segment_at y a,hy]
    rfl
  have he (t) : x n t = 0 := pad_end _ _
  have hk := hb.pos
  have hL := (sub_nonneg.mpr ha).trans hl
  refine ⟨_,hbase.clamp,ref_one hk.le hL,fun _ => he _,?_⟩
  intro i hi r
  let t := max a (min z r)
  have ht : t ∈ Icc a z := ⟨le_max_left _ _,max_le ha (min_le_left _ _)⟩
  have hv (u) (hu : u ∈ Ioo a t) (j) (hj : j ≤ n) : 0 ≤ x j u := by
    rcases hj.lt_or_eq with h'|h'
    · exact (hbase.positive hb h₀ he ⟨hu.1.le,hu.2.le.trans ht.2⟩ h').le
    · rw [h',he]
  have hvs : Real.exp (K*(t-a)) ≤ refSize K L := by
    apply le_trans (b := Real.exp (2*(3*K)*L))
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul (by linarith) (by linarith [ht.2]) (sub_nonneg.mpr ht.1) (by positivity)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
  constructor
  · rw [inv_le_iff_one_le_mul₀ ((Real.exp_pos _).trans_le hvs)]
    exact (hbase.comparison hb h₀ ht hv hi).trans (mul_le_mul_of_nonneg_left hvs
      (hbase.positive hb h₀ he ht hi).le)
  · have hi' := (hb.aux_bounds c).segment_bound (hs _ ht.1)
    rw [hy,growthWeight,max_eq_right ht.1] at hi'
    have hw : 2 * Real.exp (2*(3*K)*(t-a)) ≤ refSize K L :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))) (by norm_num)
    exact (le_abs_self (x i t)).trans ((pad_norm n (y t) i).trans ((norm_now_le y t).trans
      (hi'.trans ((mul_le_of_le_one_right (by positivity) hh).trans hw))))

end Chain

end CyclicDelay
