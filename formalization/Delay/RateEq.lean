module

public import Delay.ClockSum
public import Delay.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- Scalar integral equation on an ordered interval. -/
structure RateEq (a z : ℝ) (f v : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval f a z
  rate : ∀ᵐ t, t ∈ Ioo a z → HasDerivAt f (v t) t

variable {f g v w : ℝ → ℝ} {a z s t K L : ℝ}

theorem RateEq.restrict (h : RateEq a z f v) (ha : a ≤ s) (hst : s ≤ t) (hz : t ≤ z) :
    RateEq s t f v := by
  constructor
  · apply h.ac.mono
    rw [uIcc_of_le hst,uIcc_of_le (ha.trans (hst.trans hz))]
    exact Icc_subset_Icc ha hz
  filter_upwards [h.rate] with u hu using fun h' => hu (Ioo_subset_Ioo ha hz h')

theorem RateEq.ae_eq (h : RateEq s t f v) (hst : s ≤ t) :
    ∀ᵐ u, u ∈ uIoc s t → deriv f u = v u := by
  filter_upwards [h.rate,volume.ae_ne t] with u hu hn
  rw [uIoc_of_le hst]
  intro ht
  exact (hu ⟨ht.1,ht.2.lt_of_ne hn⟩).deriv

theorem RateEq.integral (h : RateEq s t f v) (hst : s ≤ t) :
    (∫ u in s..t, v u) = f t - f s :=
  (intervalIntegral.integral_congr_ae (h.ae_eq hst)).symm.trans h.ac.integral_deriv_eq_sub

theorem RateEq.integrable (h : RateEq s t f v) (hst : s ≤ t) :
    IntervalIntegrable v volume s t :=
  h.ac.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (h.ae_eq hst))

theorem RateEq.mono (h : RateEq s t f v) (hst : s ≤ t)
    (hp : ∀ᵐ u, u ∈ Ioo s t → 0 ≤ v u) : f s ≤ f t := by
  rw [← sub_nonneg,← h.integral hst]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hst
  change ∀ᵐ u ∂volume.restrict (Icc s t), 0 ≤ v u
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hp,volume.ae_ne s,volume.ae_ne t] with u hu hs ht
  exact fun h' => hu ⟨h'.1.lt_of_ne hs.symm,h'.2.lt_of_ne ht⟩

theorem RateEq.congr (h : RateEq a z f v) (he : ∀ᵐ u, u ∈ Ioo a z → v u = w u) :
    RateEq a z f w := by
  refine ⟨h.ac,?_⟩
  filter_upwards [h.rate,he] with u hu he'
  intro ht
  rw [← he' ht]
  exact hu ht

theorem RateEq.sub (h : RateEq a z f v) (h' : RateEq a z g w) :
    RateEq a z (fun r => f r-g r) (fun r => v r-w r) := by
  refine ⟨h.ac.sub h'.ac,?_⟩
  filter_upwards [h.rate,h'.rate] with u hu hu' using fun ht => (hu ht).sub (hu' ht)

theorem RateEq.mul (h : RateEq a z f v) (h' : RateEq a z g w) :
    RateEq a z (fun r => f r*g r) (fun r => v r*g r+f r*w r) := by
  refine ⟨h.ac.mul h'.ac,?_⟩
  filter_upwards [h.rate,h'.rate] with u hu hu' using fun ht => (hu ht).mul (hu' ht)

theorem RateEq.div (h : RateEq a z f v) (h' : RateEq a z g w) (hz : a ≤ z)
    {m M : ℝ} (hm : 0 < m) (hg : ∀ r ∈ Icc a z, g r ∈ Icc m M) :
    RateEq a z (fun r => f r/g r) (fun r => (v r*g r-f r*w r)/g r^2) := by
  have hc : ContDiffOn ℝ 1 (fun x : ℝ => x⁻¹) (Icc m M) :=
    contDiffOn_id.inv fun _ hr => (hm.trans_le hr.1).ne'
  obtain ⟨C,hC⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have ha : MapsTo g (uIcc a z) (Icc m M) := by rw [uIcc_of_le hz]; exact fun _ => hg _
  constructor
  · simp only [div_eq_mul_inv]
    exact h.ac.mul (hC.comp_absolutelyContinuousOnInterval ha h'.ac)
  filter_upwards [h.rate,h'.rate] with u hu hu'
  intro ht
  exact (hu ht).div (hu' ht) (hm.trans_le (hg _ (Ioo_subset_Icc_self ht)).1).ne'

theorem RateEq.bounded_lip (h : RateEq a z f v) (hk : 0 ≤ K)
    (hb : ∀ᵐ r, r ∈ Ioo a z → |v r| ≤ K) :
    LipschitzOnWith ⟨K,hk⟩ f (Icc a z) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm t s]
    exact this _ hs _ ht (le_of_not_ge hst)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),
    ← (h.restrict hs.1 hst ht.2).integral hst,← Real.norm_eq_abs]
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (f := v) (g := fun _ => K) hst (by
      filter_upwards [hb,volume.ae_ne t] with u hu hn using fun h' =>
        hu ⟨hs.1.trans_lt h'.1,(h'.2.lt_of_ne hn).trans_le ht.2⟩)
    intervalIntegrable_const
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi
  exact hi

theorem InRange.integrable (h : InRange f K L) (s t : ℝ) :
    IntervalIntegrable f volume s t := by
  apply (intervalIntegrable_const (c := |K|+|L|)).mono_fun h.1.aestronglyMeasurable.restrict
  apply ae_restrict_of_ae
  filter_upwards [h.2] with r hr
  simp only [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (abs_nonneg K) (abs_nonneg L))]
  exact abs_le.mpr ⟨by linarith [hr.1,neg_le_abs K,abs_nonneg L],
    by linarith [hr.2,le_abs_self L,abs_nonneg K]⟩

theorem Solves.rateEq {F : Law c} {x : Curve c} (h : Solves F x a z) (i : Row c) :
    RateEq a z (fun u => x u i) (fun u => F u (segment x u) i) := by
  refine ⟨(h.2 i).1,?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (h.2 i).2] with u hu
  exact fun ht => hu (Ioo_subset_Icc_self ht)

theorem LawBounds.sol_lip {F : Law c} {x : Curve c} (h : LawBounds F K)
    (hx : Solves F x a z) (i : Row c) :
    ∃ C, LipschitzOnWith C (fun u => x u i) (Icc a z) := by
  obtain ⟨B,hB⟩ := isCompact_Icc (a := a) (b := z) |>.bddAbove_image
    (continuous_segment x).norm.continuousOn
  have hk := h.pos
  refine ⟨_,(hx.rateEq i).bounded_lip (K := K*|B|) (by positivity) ?_⟩
  filter_upwards [h.growth i] with u hu
  intro ht
  exact (hu _).trans (mul_le_mul_of_nonneg_left
    ((hB (mem_image_of_mem _ (Ioo_subset_Icc_self ht))).trans (le_abs_self _)) hk.le)

end CyclicDelay
