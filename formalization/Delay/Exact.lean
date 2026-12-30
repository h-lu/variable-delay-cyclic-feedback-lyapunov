module

public import Delay.Extension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

/-- The hypotheses of the exact equation on a finite evolution interval. -/
structure ExactOn (η : Arguments c) (q : Coeff c) (b : Bounds) (x : Curve c) (a z : ℝ) : Prop where
  clocks : Clocks η
  bounds : BoundedBy q b
  gate : Gated η q
  sol : Solves (rhs q η) x a z

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z s t C σ : ℝ} {i : Row c}

theorem ExactOn.restrict (h : ExactOn η q b x a z) (has : a ≤ s) (hst : s ≤ t) (htz : t ≤ z) :
    ExactOn η q b x s t :=
  ⟨h.clocks,h.bounds,h.gate,h.sol.restrict has hst htz⟩

def backCoeff (q : Coeff c) (i : Row c) (s : ℝ) : ℝ :=
  if hi : i.val = 0 then 0 else q.back ⟨i,hi⟩ s

def drive (η : Arguments c) (x : Curve c) (i : Row c) (s : ℝ) : ℝ :=
  rowSign i * x (η.read (sender i) s) (sender i)

theorem continuous_coord (x : Curve c) (i : Row c) : Continuous (fun t => x t i) :=
  (continuous_apply i).comp x.continuous

theorem Clocks.continuous_drive (hη : Clocks η) (x : Curve c) (i : Row c) :
    Continuous (drive η x i) :=
  continuous_const.mul ((continuous_coord x _).comp (hη _).1)

theorem rhs_segment (η : Arguments c) (q : Coeff c) (x : Curve c) (i : Row c) (s : ℝ) :
    rhs q η s (segment x s) i = q.a i s * x s i +
      backCoeff q i s * x s (previous i) + q.b i s * drive η x i s := by
  simp only [rhs,segment_at,segment_read,reverseTerm,backCoeff,drive]
  split <;> ring

theorem BoundedBy.backCoeff (h : BoundedBy q b) (i : Row c) :
    InRange (CyclicDelay.backCoeff q i) 0 b.M := by
  unfold CyclicDelay.backCoeff
  by_cases he : i.val = 0
  · simp only [dite_eq_left he]
    exact ⟨aemeasurable_const,Eventually.of_forall fun _ => ⟨le_rfl,b.pos.le⟩⟩
  · simp only [dite_eq_right he]
    exact h.2 _

theorem Gated.backCoeff (h : Gated η q) (i : Row c) :
    ∀ᵐ s, (i.val ≠ 0 ∧ lag η i s = 0) ∨ CyclicDelay.backCoeff q i s = 0 := by
  by_cases he : i.val = 0
  · exact Eventually.of_forall fun _ => .inr (by simp [CyclicDelay.backCoeff,he])
  · filter_upwards [h ⟨i,he⟩] with s hs
    simp only [CyclicDelay.backCoeff,dite_eq_right he]
    exact hs.imp_left (fun hh => ⟨he,hh⟩)

/-- Row inequalities can be integrated without assuming pointwise differentiability. -/
theorem ExactOn.increment_le (h : ExactOn η q b x a z)
    (has : a ≤ s) (hst : s ≤ t) (htz : t ≤ z) (i : Row c)
    (hb : ∀ᵐ u, u ∈ Icc s t → σ * rhs q η u (segment x u) i ≤ C) :
    σ * x t i - σ * x s i ≤ (t-s)*C := by
  have hh := h.bounds.lawBounds h.clocks.measurable
  have hi := intervalIntegral.integral_mono_ae_restrict
    (f := fun u => σ * rhs q η u (segment x u) i) (g := fun _ => C) hst
    ((hh.integrable x i s t).const_mul σ) intervalIntegrable_const
    ((ae_restrict_iff' measurableSet_Icc).mpr hb)
  rwa [intervalIntegral.integral_const_mul, (h.sol.restrict has hst htz).integral i,
    mul_sub,intervalIntegral.integral_const,smul_eq_mul] at hi

theorem ExactOn.increment_ge (h : ExactOn η q b x a z)
    (has : a ≤ s) (hst : s ≤ t) (htz : t ≤ z) (i : Row c)
    (hb : ∀ᵐ u, u ∈ Icc s t → C ≤ σ * rhs q η u (segment x u) i) :
    (t-s)*C ≤ σ * x t i - σ * x s i := by
  have hi := h.increment_le has hst htz i (σ := -σ) (C := -C) (by
    filter_upwards [hb] with u hu
    intro hv
    rw [neg_mul]
    exact neg_le_neg (hu hv))
  linarith

theorem eventual_interval {P : ℝ → Prop} (h : ∀ᶠ v in 𝓝 t, P v) :
    ∀ᶠ u in 𝓝 t, ∀ v ∈ uIcc t u, P v := by
  obtain ⟨l,r,ht,hsub⟩ := h.exists_Ioo_subset
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact fun _ hv => hsub (ordConnected_Ioo.uIcc_subset ht hu hv)

theorem sign_abs {z : ℝ} (h : |σ| = 1) (hz : 0 < σ*z) : σ*z = |z| := by
  rw [← abs_of_pos hz,abs_mul,h,one_mul]

theorem sign_agree {z y : ℝ} (h : |σ| = 1) (hz : 0 < σ*z) (hy : 0 < σ*y) :
    0 < z*y := by
  have he := mul_pos hz hy
  rw [mul_mul_mul_comm,← sq, ← sq_abs,h,one_pow,one_mul] at he
  exact he

theorem orient (z : ℝ) : ∃ σ : ℝ, |σ| = 1 ∧ σ*z = |z| := by
  rcases le_total 0 z with h|h
  · exact ⟨1,by simp,by simp [abs_of_nonneg h]⟩
  · exact ⟨-1,by simp,by simp [abs_of_nonpos h]⟩

theorem mul_bound_pos {a y M : ℝ} (ha : a ∈ Icc 0 M) (hC : 0 ≤ C) (hy : y ≤ C) :
    a*y ≤ M*C :=
  (mul_le_mul_of_nonneg_left hy ha.1).trans (mul_le_mul_of_nonneg_right ha.2 hC)

theorem ExactOn.signed_bound (h : ExactOn η q b x a z) (i : Row c)
    (hs : |σ| = 1) (hc : 0 ≤ C) :
    ∀ᵐ u, |x u i| ≤ C → σ * drive η x i u ≤ C →
      (i.val ≠ 0 → lag η i u = 0 → σ * x u (previous i) ≤ C) →
      σ * rhs q η u (segment x u) i ≤ 3*b.M*C := by
  filter_upwards [(h.bounds.1 i).1.2,(h.bounds.1 i).2.2,
    (h.bounds.backCoeff i).2, h.gate.backCoeff i] with u ha hb hd hg
  intro hx hr hl
  have h₁ : σ * (q.a i u * x u i) ≤ b.M * C := by
    apply (le_abs_self _).trans
    rw [abs_mul,hs,one_mul,abs_mul]
    exact mul_le_mul (abs_le.mpr ha) hx (abs_nonneg _) b.pos.le
  have h₂ : backCoeff q i u * (σ * x u (previous i)) ≤ b.M * C := by
    rcases hg with ⟨hi,hz⟩|he
    · exact mul_bound_pos hd hc (hl hi hz)
    · rw [he,zero_mul]; exact mul_nonneg b.pos.le hc
  have h₃ := mul_bound_pos (a := q.b i u) ⟨b.hβ.le.trans hb.1,hb.2⟩ hc hr
  rw [rhs_segment]
  linarith only [h₁,h₂,h₃]

end CyclicDelay
