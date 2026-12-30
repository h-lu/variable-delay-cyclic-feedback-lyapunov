module

public import Delay.Periodic
public import Delay.StartCompact
public import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
public import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
public import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic

theorem compact_of_along {X : Type} [PseudoMetricSpace X] {S : Set X}
    (h : ∀ f : ℕ → X, (∀ n, f n ∈ S) → ∃ x ∈ S, Tendsto f along (𝓝 x)) :
    IsCompact S := by
  apply isCompact_iff_isSeqCompact.mpr
  intro f hf
  obtain ⟨x,hx,ht⟩ := h f hf
  refine ⟨x,hx,MapClusterPt.tendsto_subseq ?_⟩
  exact mapClusterPt_iff_frequently.mpr fun _ hs =>
    (ht.eventually hs).frequently.filter_mono along_le

def historiesLip (c : Cycle) (B K : ℝ) : Set (History c) :=
  {φ | ‖φ‖ ≤ B ∧ ∀ θ ψ : Window c, ‖φ θ-φ ψ‖ ≤ K*|θ.val-ψ.val|}

theorem limit_histories {B K : ℝ} (hK : 0 ≤ K) {δ : ℕ → ℝ} (hd : Tendsto δ along (𝓝 0))
    {f : ℕ → History c} (hf : ∀ᶠ n in along, ‖f n‖ ≤ B ∧
      ∀ θ ψ : Window c, ‖f n θ-f n ψ‖ ≤ K*|θ.val-ψ.val| + δ n) :
    ∃ φ ∈ historiesLip c B K, Tendsto f along (𝓝 φ) := by
  have hp (θ : Window c) : ∃ z, Tendsto (fun n => f n θ) along (𝓝 z) :=
    bounded_limit (C := B) (hf.mono fun n hn => ((f n).norm_coe_le_norm θ).trans hn.1)
  choose g hg using hp
  have hl (θ ψ : Window c) : ‖g θ-g ψ‖ ≤ K*|θ.val-ψ.val| := by
    simpa only [add_zero] using le_of_tendsto_of_tendsto ((hg θ).sub (hg ψ)).norm
      (hd.const_add (K*|θ.val-ψ.val|)) (hf.mono fun n hn => hn.2 θ ψ)
  have hc : Continuous g := by
    apply LipschitzWith.continuous (K := ⟨K,hK⟩)
    exact LipschitzWith.of_dist_le_mul fun θ ψ => by
      rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq]
      exact hl θ ψ
  let φ : History c := ⟨g,hc⟩
  have ht : Tendsto f along (𝓝 φ) := by
    have : Nonempty (Window c) := ⟨origin c⟩
    apply Vary.to_map
    intro θ u hu
    have hu' : Tendsto (fun n => (u n).val) along (𝓝 θ.val) :=
      continuous_subtype_val.continuousAt.tendsto.comp hu
    have hv := (((hu'.const_sub θ.val).abs).const_mul K).add hd
    rw [sub_self,abs_zero,mul_zero,zero_add] at hv
    apply (hg θ).congr_dist
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hf.mono fun n hn => by rw [dist_eq_norm]; exact hn.2 θ (u n)) hv
  exact ⟨φ,⟨le_of_tendsto ht.norm (hf.mono fun _ hn => hn.1),hl⟩,ht⟩

theorem histories_compact (c : Cycle) (B : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    IsCompact (historiesLip c B K) := by
  apply compact_of_along
  intro f hf
  exact limit_histories hK (δ := fun _ => 0) tendsto_const_nhds (Eventually.of_forall
    fun n => ⟨(hf n).1,fun θ ψ => by rw [add_zero]; exact (hf n).2 θ ψ⟩)

theorem LawBounds.compact {F : Law c} {U : Operators c} {K s t : ℝ}
    (h : LawBounds F K) (hU : Represents (Solves F) U) (ht : s+c.r ≤ t) :
    IsCompactOperator (U t s) := by
  have hs : s ≤ t := by linarith [c.hr]
  let B := CyclicDelay.grow K (t-s)
  have hB : 0 < B := grow_pos _ _
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (U t s).toLinearMap one_pos).mpr
  refine ⟨_,histories_compact c B (mul_nonneg h.pos.le hB.le),?_⟩
  rintro _ ⟨φ,hφ,rfl⟩
  have hφ' : ‖φ‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hφ
  obtain ⟨x,hx,hf,hu⟩ := hU.trajectory s φ
  have hb (u : ℝ) (h' : u ∈ Icc s t) : ‖segment x u‖ ≤ B := by
    apply (h.grow (hf u h'.1) (sub_le_sub h'.2 le_rfl)).trans
    rw [hx]
    exact mul_le_of_le_one_right hB.le hφ'
  have hm (θ : Window c) : t+θ.val ∈ Icc s t :=
    ⟨by linarith [θ.property.1],add_le_of_nonpos_right θ.property.2⟩
  change U t s φ ∈ _
  rw [hu t hs]
  refine ⟨hb t ⟨hs,le_rfl⟩,fun θ ψ => ?_⟩
  change ‖x (t+θ.val)-x (t+ψ.val)‖ ≤ _
  simpa only [add_sub_add_left_eq_sub] using h.increment (hf t hs) hb (hm θ) (hm ψ)

theorem continuous_assemble (c : Cycle) :
    Continuous (fun p : History c × History c => assemble p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change Continuous (fun p : (History c × History c) × Window c =>
    ((p.1.1 p.2 i : ℝ) : ℂ) + (p.1.2 p.2 i : ℝ) * Complex.I)
  fun_prop

theorem Complexifies.compact {A : History c →L[ℝ] History c} {M : ComplexOperator c}
    (h : Complexifies A M) (ha : IsCompactOperator A) : IsCompactOperator M := by
  obtain ⟨S,hS,hA⟩ := (isCompactOperator_iff_image_closedBall_subset_compact
    A.toLinearMap one_pos).mp ha
  apply (isCompactOperator_iff_image_closedBall_subset_compact M.toLinearMap one_pos).mpr
  refine ⟨_,(hS.prod hS).image (continuous_assemble c),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
  refine ⟨(realPart (M z),imagPart (M z)),⟨?_,?_⟩,assemble_parts _⟩
  · exact hA ⟨realPart z,by simpa [Metric.mem_closedBall] using (norm_realPart z).trans hz',
      (h z).1.symm⟩
  · exact hA ⟨imagPart z,by simpa [Metric.mem_closedBall] using (norm_imagPart z).trans hz',
      (h z).2.symm⟩

theorem Complexifies.pow {A : History c →L[ℝ] History c} {M : ComplexOperator c}
    (h : Complexifies A M) (n : ℕ) : Complexifies (A^n) (M^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun _ => ⟨rfl,rfl⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.comp h

def PowerCompact {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) :=
  ∃ N : ℕ, 0 < N ∧ IsCompactOperator (A^N)

theorem PeriodicData.powerCompact {q : Coeff c} {η : Arguments c} {T : ℝ} {b : Bounds}
    {U : Operators c} {s : ℝ} {M : ComplexOperator c} (hp : PeriodicData q η T)
    (hb : BoundedBy q b) (hU : Represents (Solves (rhs q η)) U) (hT : 0 < T)
    (hM : Complexifies (U (s+T) s) M) : PowerCompact M := by
  obtain ⟨n,hn⟩ := exists_nat_gt (c.r/T)
  have he := (div_lt_iff₀ hT).mp hn
  have hl := hb.lawBounds hp.measurable
  refine ⟨n,by exact_mod_cast (div_pos c.hr hT).trans hn,(hM.pow n).compact ?_⟩
  have hu : (U (s+T) s)^n = U (s+n*T) s := by
    ext1 φ
    rw [pow_apply_eq_iterate]
    exact hU.iterate hl hp.law hT.le s n φ
  rw [hu]
  exact hl.compact hU (by linarith)


end CyclicDelay
