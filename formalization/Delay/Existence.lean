module

public import Delay.Weighted
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Picard

abbrev BCurves (c : Cycle) := BoundedContinuousFunction ℝ (Row c → ℝ)

variable {F : Law c} {K : ℝ}

def inflate (K s : ℝ) (x : BCurves c) : Curve c :=
  ⟨fun u => growthWeight K s u • x u, (continuous_weight _ _).smul x.continuous⟩

theorem inflate_diff (hk : 0 < K) (s : ℝ) (x y : BCurves c) (u : ℝ) :
    ‖segment (inflate K s x) u - segment (inflate K s y) u‖ ≤ growthWeight K s u * ‖x-y‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))).mpr
  intro θ
  let v := u + θ.val
  change ‖growthWeight K s v • x v - growthWeight K s v • y v‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos _ _ _)]
  exact mul_le_mul (weight_le hk s (add_le_of_nonpos_right θ.property.2))
    ((x-y).norm_coe_le_norm v) (norm_nonneg _) (weight_pos _ _ _).le

def heldHistory (s : ℝ) (φ : History c) (t : ℝ) : Row c → ℝ :=
  φ (projIcc (-c.r) 0 (neg_nonpos.mpr c.hr.le) (t - s))

def step (F : Law c) (K s : ℝ) (φ : History c) (x : BCurves c) (t : ℝ) : Row c → ℝ :=
  (growthWeight K s t)⁻¹ •
    (heldHistory s φ t + (fun i => ∫ u in s..max s t, F u (segment (inflate K s x) u) i))

theorem continuous_step (h : LawBounds F K) (s : ℝ) (φ : History c) (x : BCurves c) :
    Continuous (step F K s φ x) := by
  apply ((continuous_weight K s).inv₀ (fun t => (weight_pos _ _ _).ne')).smul
  apply Continuous.add (φ.continuous.comp (continuous_projIcc.comp
    (continuous_id.sub continuous_const)))
  apply continuous_pi
  intro i
  exact (intervalIntegral.continuous_primitive (h.integrable (inflate K s x) i) s).comp
    (continuous_const.max continuous_id)

theorem step_diff (h : LawBounds F K) (s : ℝ) (φ : History c) (x y : BCurves c) (t : ℝ) :
    ‖step F K s φ x t - step F K s φ y t‖ ≤ ‖x-y‖ / 2 := by
  unfold step
  rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (weight_pos _ _ _)), inv_mul_le_iff₀ (weight_pos _ _ _)]
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (weight_pos _ _ _).le (by positivity))).mpr
  intro i
  have hh := h.integral_diff (x := inflate K s x) (y := inflate K s y)
    (le_max_left s t) (norm_nonneg (x-y)) (fun u _ => inflate_diff h.pos s x y u) i
  simpa only [Pi.sub_apply, growthWeight, max_eq_right (le_max_left s t)] using hh

theorem step_bound (h : LawBounds F K) (s : ℝ) (φ : History c) (x : BCurves c) (t : ℝ) :
    ‖step F K s φ x t‖ ≤ ‖x‖ / 2 + ‖φ‖ := by
  have hdiff := step_diff h s φ x 0 t
  rw [sub_zero] at hdiff
  apply (norm_le_norm_sub_add _ (step F K s φ 0 t)).trans (add_le_add hdiff _)
  have hz (u : ℝ) : segment (inflate K s (0 : BCurves c)) u = 0 := by
    ext θ i
    change (growthWeight K s _ • (0 : Row c → ℝ)) i = 0
    rw [smul_zero]
    rfl
  simp only [step, hz, h.zero, intervalIntegral.integral_zero]
  change ‖(growthWeight K s t)⁻¹ • (heldHistory s φ t + (0 : Row c → ℝ))‖ ≤ _
  rw [add_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (weight_pos _ _ _)),
    inv_mul_le_iff₀ (weight_pos _ _ _)]
  exact (φ.norm_coe_le_norm _).trans
    (le_mul_of_one_le_left (norm_nonneg _) (weight_one h.pos _ _))

def iteration (h : LawBounds F K) (s : ℝ) (φ : History c) (x : BCurves c) : BCurves c :=
  BoundedContinuousFunction.ofNormedAddCommGroup (step F K s φ x)
    (continuous_step h s φ x) (‖x‖ / 2 + ‖φ‖) (step_bound h s φ x)

theorem contraction (h : LawBounds F K) (s : ℝ) (φ : History c) :
    ContractingWith (1/2) (iteration h s φ) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  rw [dist_eq_norm, dist_eq_norm]
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div, inv_mul_eq_div]
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (step_diff h s φ x y)

end Picard

open Picard

variable {F : Law c} {K : ℝ}

theorem LawBounds.exists_forward (h : LawBounds F K) (s : ℝ) (φ : History c) :
    ∃ x, segment x s = φ ∧ Forward (Solves F) x s := by
  obtain ⟨y, hy⟩ : ∃ y, iteration h s φ y = y :=
    ⟨_, (contraction h s φ).fixedPoint_isFixedPt⟩
  let x := inflate K s y
  have hfix (u : ℝ) :
      x u = heldHistory s φ u + (fun i => ∫ v in s..max s u, F v (segment x v) i) := by
    have hpt : step F K s φ y u = y u := congrArg (fun z : BCurves c => z u) hy
    change growthWeight K s u • y u = _
    rw [← hpt, step, smul_inv_smul₀ (weight_pos _ _ _).ne']
  have hold (u : ℝ) (hu : u ≤ s) : x u = heldHistory s φ u := by
    rw [hfix u, max_eq_left hu]
    ext i
    simp
  have hinit : segment x s = φ := by
    apply ContinuousMap.ext
    intro θ
    change x (s + θ.val) = φ θ
    rw [hold _ (add_le_of_nonpos_right θ.property.2), heldHistory, add_sub_cancel_left,
      projIcc_of_mem _ θ.property]
  refine ⟨x, hinit, fun t ht => (h.solves_iff ht).mpr ?_⟩
  intro u hu i
  rw [hfix u, max_eq_right hu.1, Pi.add_apply, hold s le_rfl]
  have he : heldHistory s φ u = heldHistory s φ s := by
    unfold heldHistory
    congr 1
    apply Subtype.ext
    simp [projIcc, sub_nonneg.mpr hu.1, neg_nonpos.mpr c.hr.le]
  rw [he]

theorem LawBounds.wellPosed (h : LawBounds F K) : WellPosed (Solves F) := by
  intro s φ
  obtain ⟨x, hx, hf⟩ := h.exists_forward s φ
  exact ⟨x, hx, hf, fun _ _ hy hsol => h.unique hsol (hf _ hsol.1) (hy.trans hx.symm)⟩

/-- The first conjunct of Theorem A, without any restriction on the pattern. -/
theorem graph_wellPosed (c : Cycle) (η : Arguments c) (hη : Clocks η) (J : Set (Link c)) :
    ∀ q, OfPattern J q → WellPosed (Solves (rhs q η)) := by
  rintro q ⟨_, b, hb⟩
  exact (hb.lawBounds hη.measurable).wellPosed

/-- The control IVP in Theorem B. In particular, actual read maps need no monotonicity. -/
theorem Permitted.controlIVP {q : Coeff c} {ξ : Arguments c} {p : Parameters}
    {d : Data c} {ν₀ : ℝ} (h : Permitted p d q ξ) (hd : Admissible p ν₀ d) :
    ControlIVP q ξ d.error := by
  intro u hu
  exact ((h.1.lawBounds (ξ := ξ) fun j => (h.2.2 j).1).add
    (control_bounds p.bounds hu hd.2.2.2.2.2.2.1)).wellPosed

end CyclicDelay
