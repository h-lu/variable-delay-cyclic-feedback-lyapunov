module

public import Delay.Integral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

structure LawLinear (F : Law c) : Prop where
  add : ∀ t (φ ψ : History c) i, F t (φ + ψ) i = F t φ i + F t ψ i
  scale : ∀ t (a : ℝ) (φ : History c) i, F t (a • φ) i = a * F t φ i

variable {q : Coeff c} {b : Bounds} {η ξ : Arguments c}
  {u : Signal c} {E : ℝ → ℝ} {ℓ : Feedback c} {F G : Law c}

theorem LawLinear.plus (hf : LawLinear F) (hg : LawLinear G) :
    LawLinear (fun t φ i => F t φ i + G t φ i) where
  add t φ ψ i := by rw [hf.add, hg.add, add_add_add_comm]
  scale t a φ i := by rw [hf.scale, hg.scale, mul_add]

theorem LawLinear.zero (h : LawLinear F) (t : ℝ) (i : Row c) : F t 0 i = 0 := by
  simpa using h.scale t 0 0 i

theorem LawLinear.sub (h : LawLinear F) (t : ℝ) (φ ψ : History c) (i : Row c) :
    F t (φ - ψ) i = F t φ i - F t ψ i := by
  apply eq_sub_iff_add_eq.mpr
  rw [← h.add, sub_add_cancel]

theorem rhs_linear (q : Coeff c) (ξ : Arguments c) : LawLinear (rhs q ξ) where
  add t φ ψ i := by
    simp only [rhs, reverseTerm, observe, ContinuousMap.add_apply, Pi.add_apply]
    split <;> ring
  scale t a φ i := by
    simp only [rhs, reverseTerm, observe, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    split <;> ring

theorem feedback_linear (ℓ : Feedback c) : LawLinear (fun t φ i => ℓ i t φ) where
  add _ φ ψ _ := map_add _ φ ψ
  scale _ a φ _ := map_smul _ a φ

theorem Bounds.pos (b : Bounds) : 0 < b.M := b.hβ.trans_le b.hβM

theorem Clocks.measurable (h : Clocks η) (j : Row c) : AEMeasurable (η.read j) volume :=
  (h j).1.aemeasurable

theorem BoundedBy.rhs_measurable (h : BoundedBy q b)
    (hξ : ∀ j, AEMeasurable (ξ.read j) volume) (x : Curve c) (i : Row c) :
    AEMeasurable (fun t => rhs q ξ t (segment x t) i) volume := by
  have hc (j : Row c) : Continuous (fun t => x t j) :=
    (continuous_apply j).comp x.continuous
  simp only [rhs, segment_at, segment_read]
  apply AEMeasurable.add
  · apply AEMeasurable.add (((h.1 i).1.1).mul (hc i).aemeasurable)
    by_cases hi : i.val = 0
    · simp only [reverseTerm, dite_eq_left hi]
      exact aemeasurable_const
    · simp only [reverseTerm, dite_eq_right hi]
      exact (h.2 ⟨i, hi⟩).1.mul (hc _).aemeasurable
  · exact (aemeasurable_const.mul (h.1 i).2.1).mul
      ((hc (sender i)).measurable.comp_aemeasurable (hξ (sender i)))

theorem BoundedBy.rhs_growth (h : BoundedBy q b) (ξ : Arguments c) (i : Row c) :
    ∀ᵐ t, ∀ φ, ‖rhs q ξ t φ i‖ ≤ 3 * b.M * ‖φ‖ := by
  have hback : ∀ᵐ t, ∀ j, q.back j t ∈ Icc 0 b.M :=
    ae_all_iff.mpr fun j => (h.2 j).2
  filter_upwards [(h.1 i).1.2, (h.1 i).2.2, hback] with t ha hb hr
  intro φ
  let θ : Window c := ⟨0, neg_nonpos.mpr c.hr.le, le_rfl⟩
  have bound (a : ℝ) (ha : |a| ≤ b.M) (z : Window c) (j : Row c) :
      ‖a * φ z j‖ ≤ b.M * ‖φ‖ := by
    rw [norm_mul]
    exact mul_le_mul ha (norm_coord_le φ z j) (norm_nonneg _) b.pos.le
  have h₁ := bound (q.a i t) (abs_le.mpr ha) θ i
  have h₂ : ‖reverseTerm q t (φ θ) i‖ ≤ b.M * ‖φ‖ := by
    unfold reverseTerm
    split
    · rw [norm_zero]
      exact mul_nonneg b.pos.le (norm_nonneg _)
    · next hi =>
      apply bound
      rw [abs_of_nonneg (hr ⟨i, hi⟩).1]
      exact (hr _).2
  have h₃ : ‖rowSign i * q.b i t * (observe ξ t φ i).2‖ ≤ b.M * ‖φ‖ := by
    apply bound
    rw [abs_mul, rowSign_abs, one_mul, abs_of_nonneg (b.hβ.le.trans hb.1)]
    exact hb.2
  calc
    _ ≤ (b.M * ‖φ‖ + b.M * ‖φ‖) + b.M * ‖φ‖ :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
    _ = _ := by ring

theorem BoundedBy.lawBounds (h : BoundedBy q b)
    (hξ : ∀ j, AEMeasurable (ξ.read j) volume) : LawBounds (rhs q ξ) (3*b.M) where
  pos := mul_pos (by norm_num) b.pos
  zero := (rhs_linear q ξ).zero
  measurable := h.rhs_measurable hξ
  lip i := by
    filter_upwards [h.rhs_growth ξ i] with t ht
    intro φ ψ
    rw [← (rhs_linear q ξ).sub]
    exact ht _

theorem control_bounds (b : Bounds) (hu : ∀ i, InRange (u i) (-1) 1)
    (hE : InRange E 0 b.M) :
    LawBounds (fun t φ i => u i t * E t * ‖φ‖) b.M where
  pos := b.pos
  zero t i := by simp
  measurable x i := ((hu i).1.mul hE.1).mul (continuous_segment x).norm.aemeasurable
  lip i := by
    filter_upwards [(hu i).2, hE.2] with t ht h
    intro φ ψ
    have he : |u i t * E t| ≤ b.M := by
      rw [abs_mul, abs_of_nonneg h.1]
      simpa only [one_mul] using mul_le_mul (abs_le.mpr ht) h.2 h.1 zero_le_one
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul he (abs_norm_sub_norm_le φ ψ) (abs_nonneg _) b.pos.le

/-- Pointwise measurability of the feedback against fixed histories suffices.
No operator-norm measurability assumption is made. -/
theorem LinearError.measurable (h : LinearError ℓ E) (x : Curve c) (i : Row c) :
    AEMeasurable (fun t => ℓ i t (segment x t)) volume := by
  have hs := (continuous_segment x).stronglyMeasurable
  refine aemeasurable_of_tendsto_metrizable_ae
    (f := fun n t => ℓ i t (hs.approx n t)) atTop (fun n => ?_) ?_
  · let f := hs.approx n
    have ha : AEMeasurable (fun t => ∑ φ ∈ f.range,
        (f ⁻¹' {φ}).indicator (fun v => ℓ i v φ) t) volume :=
      Finset.aemeasurable_fun_sum _ fun φ _ => ((h i).1 φ).indicator (f.measurableSet_fiber φ)
    apply ha.congr
    filter_upwards with t
    rw [Finset.sum_eq_single_of_mem (f t) (f.mem_range_self t)]
    · exact Set.indicator_of_mem (by simp : t ∈ f ⁻¹' {f t}) _
    · intro φ _ hne
      exact Set.indicator_of_notMem (by simpa using hne.symm : t ∉ f ⁻¹' {φ}) _
  · filter_upwards with t
    exact (ℓ i t).continuous.continuousAt.tendsto.comp (hs.tendsto_approx t)

theorem LinearError.lawBounds (h : LinearError ℓ E) (b : Bounds)
    (hE : InRange E 0 b.M) : LawBounds (fun t φ i => ℓ i t φ) b.M where
  pos := b.pos
  zero := (feedback_linear ℓ).zero
  measurable := h.measurable
  lip i := by
    filter_upwards [(h i).2, hE.2] with t ht he
    intro φ ψ
    rw [← map_sub]
    exact ((ℓ i t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (ht.trans he.2) (norm_nonneg _))

end CyclicDelay
