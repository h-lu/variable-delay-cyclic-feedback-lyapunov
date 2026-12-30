module

public import Delay.Geometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

/-- This condition will be proved for the specific laws. Its estimates hold outside
a single null set for each row, independently of the two histories. -/
structure LawBounds (F : Law c) (K : ℝ) : Prop where
  pos : 0 < K
  zero : ∀ t i, F t 0 i = 0
  measurable : ∀ (x : Curve c) i, AEMeasurable (fun t => F t (segment x t) i) volume
  lip : ∀ i, ∀ᵐ t, ∀ φ ψ : History c, ‖F t φ i - F t ψ i‖ ≤ K * ‖φ - ψ‖

variable {F G : Law c} {K L s t : ℝ} {x : Curve c}

theorem LawBounds.add (h : LawBounds F K) (g : LawBounds G L) :
    LawBounds (fun u φ i => F u φ i + G u φ i) (K+L) where
  pos := add_pos h.pos g.pos
  zero u i := by simp [h.zero, g.zero]
  measurable y i := (h.measurable y i).add (g.measurable y i)
  lip i := by
    filter_upwards [h.lip i, g.lip i] with u h₁ h₂
    intro φ ψ
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ φ ψ) (h₂ φ ψ))

theorem LawBounds.growth (h : LawBounds F K) (i : Row c) :
    ∀ᵐ u, ∀ φ, ‖F u φ i‖ ≤ K * ‖φ‖ := by
  filter_upwards [h.lip i] with u hu
  exact fun φ => by simpa [h.zero] using hu φ 0

theorem LawBounds.integrable (h : LawBounds F K) (y : Curve c) (i : Row c) (a b : ℝ) :
    IntervalIntegrable (fun v => F v (segment y v) i) volume a b := by
  have hc : Continuous (fun v => K * ‖segment y v‖) :=
    continuous_const.mul (continuous_segment y).norm
  apply (hc.intervalIntegrable a b).mono_fun (h.measurable y i).aestronglyMeasurable.restrict
  apply ae_restrict_of_ae
  filter_upwards [h.growth i] with u hu
  exact (hu _).trans (le_abs_self _)

theorem Solves.integral (h : Solves F x s t) (i : Row c) :
    (∫ u in s..t, F u (segment x u) i) = x t i - x s i := by
  have ht := (h.2 i).1.integral_deriv_eq_sub
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_) ht
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (h.2 i).2] with u hu
  rw [uIoc_of_le h.1]
  exact fun hx => (hu (Ioc_subset_Icc_self hx)).deriv.symm

theorem Solves.integral_at (h : Solves F x s t) {u : ℝ} (hu : u ∈ Icc s t) (i : Row c) :
    x u i = x s i + ∫ v in s..u, F v (segment x v) i := by
  rw [(h.restrict le_rfl hu.1 hu.2).integral i, add_sub_cancel]

/-- Recover the precise derivative convention on a finite continuation. Endpoints
are null and the incoming history is arbitrary. -/
theorem solves_of_integral (hst : s ≤ t)
    (hint : ∀ i, IntervalIntegrable (fun u => F u (segment x u) i) volume s t)
    (heq : ∀ u ∈ Icc s t, ∀ i, x u i = x s i + ∫ v in s..u, F v (segment x v) i) :
    Solves F x s t := by
  refine ⟨hst, fun i => ?_⟩
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have he : EqOn (fun u => x s i + ∫ v in s..u, F v (segment x v) i)
      (fun u => x u i) (uIcc s t) := by
    rw [uIcc_of_le hst]
    exact fun u hu => (heq u hu i).symm
  constructor
  · have hc : LipschitzOnWith 0 (fun _ : ℝ => x s i) (uIcc s t) := by
      intro a _ b _
      simp
    exact (hc.absolutelyContinuousOnInterval.add
      ((hint i).absolutelyContinuousOnInterval_intervalIntegral hs)).congr he
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(hint i).ae_hasDerivAt_integral, volume.ae_ne s, volume.ae_ne t]
      with u hder hne₁ hne₂
    intro hu
    have hu' : u ∈ uIcc s t := by rwa [uIcc_of_le hst]
    apply ((hder hu' s hs).const_add (x s i)).congr_of_eventuallyEq
    exact he.symm.eventuallyEq_of_mem (by
      rw [uIcc_of_le hst]
      exact Icc_mem_nhds (hu.1.lt_of_ne hne₁.symm) (hu.2.lt_of_ne hne₂))

theorem LawBounds.solves_iff (h : LawBounds F K) (hst : s ≤ t) :
    Solves F x s t ↔ ∀ u ∈ Icc s t, ∀ i, x u i = x s i + ∫ v in s..u, F v (segment x v) i :=
  ⟨fun hx _ hu i => hx.integral_at hu i,
   solves_of_integral hst (fun i => h.integrable x i s t)⟩

theorem Solves.congr_law (h : Solves F x s t)
    (heq : ∀ i, ∀ᵐ u ∂volume.restrict (Icc s t),
      F u (segment x u) i = G u (segment x u) i) : Solves G x s t := by
  refine ⟨h.1, fun i => ⟨(h.2 i).1, ?_⟩⟩
  filter_upwards [(h.2 i).2, heq i] with u hu he
  rw [← he]
  exact hu

end CyclicDelay
