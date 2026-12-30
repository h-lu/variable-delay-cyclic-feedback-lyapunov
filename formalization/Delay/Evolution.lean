module

public import Delay.Existence

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {F : Law c} {K s t : ℝ} {x y : Curve c} {U : Operators c}

theorem Solves.add (hx : Solves F x s t) (hy : Solves F y s t) (hl : LawLinear F) :
    Solves F (x+y) s t := by
  refine ⟨hx.1, fun i => ⟨(hx.2 i).1.add (hy.2 i).1, ?_⟩⟩
  filter_upwards [(hx.2 i).2, (hy.2 i).2] with u hu hv
  rw [segment_add, hl.add]
  exact hu.add hv

theorem Solves.smul (hx : Solves F x s t) (hl : LawLinear F) (a : ℝ) :
    Solves F (a • x) s t := by
  refine ⟨hx.1, fun i => ⟨(hx.2 i).1.const_smul a, ?_⟩⟩
  filter_upwards [(hx.2 i).2] with u hu
  rw [segment_smul, hl.scale]
  exact hu.const_mul a

theorem LawBounds.solves_zero (h : LawBounds F K) (hst : s ≤ t) :
    Solves F 0 s t := by
  refine (h.solves_iff hst).mpr (fun u _ i => ?_)
  have hs (v : ℝ) : segment (0 : Curve c) v = 0 := rfl
  simp [hs, h.zero]

theorem LawBounds.segment_bound (h : LawBounds F K) (hx : Solves F x s t) :
    ‖segment x t‖ ≤ (2 * growthWeight K s t) * ‖segment x s‖ := by
  have hz (v : ℝ) : segment (0 : Curve c) v = 0 := rfl
  have hh := h.segment_diff hx (h.solves_zero hx.1)
  rw [hz, hz, sub_zero, sub_zero, ← mul_assoc, mul_comm _ (2:ℝ)] at hh
  exact hh

theorem LawBounds.operators (h : LawBounds F K) (hl : LawLinear F) :
    ∃ U : Operators c, Represents (Solves F) U ∧
      ∀ s t, s ≤ t → ‖U t s‖ ≤ 2 * growthWeight K s t := by
  choose z hz using h.exists_forward
  have he (a b : ℝ) (v : History c) (w : Curve c)
      (hw : Solves F w a b) (hi : segment w a = v) :
      segment (z a v) b = segment w b :=
    h.unique ((hz a v).2 b hw.1) hw ((hz a v).1.trans hi.symm)
  let A (a b : ℝ) (hab : a ≤ b) : History c →ₗ[ℝ] History c :=
    { toFun := fun φ => segment (z a φ) b
      map_add' := fun φ ψ => he a b (φ+ψ) (z a φ + z a ψ)
        (((hz a φ).2 b hab).add ((hz a ψ).2 b hab) hl)
        (by rw [segment_add, (hz a φ).1, (hz a ψ).1])
      map_smul' := fun α φ => he a b (α • φ) (α • z a φ) (((hz a φ).2 b hab).smul hl α)
        (by rw [segment_smul, (hz a φ).1]) }
  have hnorm (a b : ℝ) (hab : a ≤ b) (φ : History c) :
      ‖A a b hab φ‖ ≤ (2 * growthWeight K a b) * ‖φ‖ := by
    have hh := h.segment_bound ((hz a φ).2 b hab)
    rw [(hz a φ).1] at hh
    exact hh
  let U : Operators c := fun b a =>
    if hab : a ≤ b then (A a b hab).mkContinuous _ (hnorm a b hab) else 0
  have hu (a b : ℝ) (hab : a ≤ b) (φ : History c) :
      U b a φ = segment (z a φ) b := by
    unfold U
    rw [dite_eq_left hab]
    rfl
  refine ⟨U, ⟨h.wellPosed, ?_⟩, ?_⟩
  · intro w a b hw
    rw [hu a b hw.1]
    exact he a b _ w hw rfl
  · intro a b hab
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by norm_num) (weight_pos _ _ _).le)
    intro φ
    rw [hu a b hab]
    exact hnorm a b hab φ

theorem Represents.initial (h : Represents (Solves F) U) (s : ℝ) (φ : History c) :
    U s s φ = φ := by
  obtain ⟨x,hx,hf,_⟩ := h.1 s φ
  rw [← hx, h.2 x s s (hf s le_rfl)]

theorem Represents.compose (h : Represents (Solves F) U) {a : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (φ : History c) : U t s (U s a φ) = U t a φ := by
  obtain ⟨x,hx,hf,_⟩ := h.1 a φ
  have hat := has.trans hst
  rw [← hx, h.2 x _ _ (hf s has), h.2 x _ _ ((hf t hat).restrict has hst le_rfl),
    h.2 x _ _ (hf t hat)]

theorem Represents.trajectory (h : Represents (Solves F) U) (s : ℝ) (φ : History c) :
    ∃ x, segment x s = φ ∧ Forward (Solves F) x s ∧ ∀ t ≥ s, U t s φ = segment x t := by
  obtain ⟨x,hx,hf,_⟩ := h.1 s φ
  exact ⟨x,hx,hf,fun t ht => by rw [← hx, h.2 x _ _ (hf t ht)]⟩

theorem Represents.continuous (h : Represents (Solves F) U) (s : ℝ) (φ : History c) :
    ContinuousOn (fun t => U t s φ) (Ici s) := by
  obtain ⟨x,_,_,hx⟩ := h.trajectory s φ
  exact (continuous_segment x).continuousOn.congr hx

variable {q : Coeff c} {η ξ : Arguments c} {p : Parameters}
  {d : Data c} {ν₀ : ℝ} {ℓ : Feedback c} {E : ℝ → ℝ} {b : Bounds}

theorem BoundedBy.operators (h : BoundedBy q b)
    (hξ : ∀ j, AEMeasurable (ξ.read j) volume) :
    ∃ U, Represents (Solves (rhs q ξ)) U :=
  (h.lawBounds hξ).operators (rhs_linear q ξ) |>.imp fun _ hu => hu.1

theorem Permitted.linear_bounds (h : Permitted p d q ξ) (hd : Admissible p ν₀ d)
    (he : LinearError ℓ d.error) :
    LawBounds (fun t φ i => rhs q ξ t φ i + ℓ i t φ) (4*p.bounds.M) := by
  rw [show 4*p.bounds.M = 3*p.bounds.M + p.bounds.M by ring]
  exact (h.1.lawBounds fun j => (h.2.2 j).1).add (he.lawBounds p.bounds hd.2.2.2.2.2.2.1)

theorem Permitted.linear_operators (h : Permitted p d q ξ) (hd : Admissible p ν₀ d)
    (he : LinearError ℓ d.error) :
    ∃ U : Operators c, Represents (LinearSolutions q ξ ℓ) U ∧
      ∀ s t, s ≤ t → ‖U t s‖ ≤ 2 * growthWeight (4*p.bounds.M) s t :=
  (h.linear_bounds hd he).operators ((rhs_linear q ξ).plus (feedback_linear ℓ))

theorem LinearError.signal (he : LinearError ℓ E) (x : Curve c) :
    MeasurableSignal (fun i t => ℓ i t (segment x t)) :=
  he.measurable x

theorem LinearError.inclusion (he : LinearError ℓ E) (hx : LinearSolutions q ξ ℓ x s t) :
    Inclusion q ξ E (fun i u => ℓ i u (segment x u)) x s t := by
  refine ⟨hx, fun i => ?_⟩
  filter_upwards [ae_restrict_of_ae (he i).2] with u hu
  exact ((ℓ i u).le_opNorm _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

end CyclicDelay
