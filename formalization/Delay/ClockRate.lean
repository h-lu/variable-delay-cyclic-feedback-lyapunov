module

public import Delay.Drop
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- A physical time as a function of a common absolutely continuous parameter. -/
structure Slow (g : ℝ → ℝ) : Prop where
  strict : StrictMono g
  lip : LipschitzWith 1 g

def scaleRate (g f : ℝ → ℝ) (t : ℝ) := deriv g t * f (g t)

variable {g f : ℝ → ℝ} {a b s t l u : ℝ} {K : ℝ≥0}

theorem Slow.cont (h : Slow g) : Continuous g := h.lip.continuous

theorem Slow.speed (h : Slow g) (t : ℝ) : deriv g t ∈ Icc (0:ℝ) 1 :=
  ⟨h.strict.monotone.deriv_nonneg,(le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs,NNReal.coe_one] using
      (norm_deriv_le_of_lipschitz (x₀ := t) h.lip))⟩

/-- Do not pull a null set back under a general clock unweighted.
Its preimage can have positive volume, but the speed there must vanish. -/
theorem Slow.weighted_ae (h : Slow g) {P : ℝ → Prop} (hp : ∀ᵐ t, P t) :
    ∀ᵐ t, deriv g t = 0 ∨ P (g t) := by
  let N := toMeasurable volume {x | ¬ P x}
  have hn : volume N = 0 := by unfold N; rw [measure_toMeasurable]; exact hp
  let S := {t | DifferentiableAt ℝ g t} ∩ g ⁻¹' N
  have hs : MeasurableSet S :=
    (measurableSet_of_differentiableAt ℝ _).inter (h.cont.measurable (measurableSet_toMeasurable _ _))
  have hzero : (∫⁻ t in S, ENNReal.ofReal (deriv g t)) = 0 := by
    rw [lintegral_deriv_eq_volume_image_of_monotoneOn hs
      (fun t ht => ht.1.hasDerivAt.hasDerivWithinAt) (h.strict.monotone.monotoneOn S)]
    exact measure_mono_null (image_subset_iff.mpr fun _ ht => ht.2) hn
  have he := (lintegral_eq_zero_iff (measurable_deriv g).ennreal_ofReal).mp hzero
  filter_upwards [h.strict.monotone.ae_differentiableAt,(ae_restrict_iff' hs).mp he] with t ht he'
  by_cases hp' : P (g t)
  · exact .inr hp'
  have hm : g t ∈ N := subset_toMeasurable _ {x | ¬ P x} hp'
  exact .inl (le_antisymm (ENNReal.ofReal_eq_zero.mp (he' ⟨ht,hm⟩)) (h.speed _).1)

theorem Slow.measurable_rate (h : Slow g) (hf : AEMeasurable f volume) :
    AEMeasurable (scaleRate g f) volume := by
  apply ((measurable_deriv g).mul (hf.measurable_mk.comp h.cont.measurable)).aemeasurable.congr
  filter_upwards [h.weighted_ae hf.ae_eq_mk] with t ht
  rcases ht with hz|he
  · simp [scaleRate,hz]
  · simp [scaleRate,he]

theorem Slow.bounds (h : Slow g) (hf : InRange f l u) :
    ∀ᵐ t, scaleRate g f t ∈ Icc (deriv g t*l) (deriv g t*u) := by
  filter_upwards [h.weighted_ae hf.2] with t ht
  rcases ht with hz|he
  · simp [scaleRate,hz]
  · exact ⟨mul_le_mul_of_nonneg_left he.1 (h.speed _).1,
      mul_le_mul_of_nonneg_left he.2 (h.speed _).1⟩

theorem Slow.mass (h : Slow g) (a b : ℝ) :
    (∫ t in a..b, deriv g t) = g b - g a :=
  h.lip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub

theorem Slow.mass_integrable (h : Slow g) (a b : ℝ) :
    IntervalIntegrable (deriv g) volume a b :=
  h.lip.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv

/-- A Lipschitz outer function does not require a derivative when the
inner clock has speed zero. -/
theorem hasDerivAt_zero_comp {A : Set ℝ} (hf : LipschitzOnWith K f A)
    (ht : A ∈ 𝓝 (g t)) (hg : HasDerivAt g 0 t) :
    HasDerivAt (f ∘ g) 0 t := by
  have hm : ∀ᶠ v in 𝓝[≠] (0:ℝ), g (t+v) ∈ A := by
    have hp : Tendsto (fun v => t+v) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
      simpa only [id_eq,add_zero] using (tendsto_const_nhds (x := t) |>.add
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ) (a := (0:ℝ)))))
    exact (hg.continuousAt.tendsto.comp hp).eventually ht
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_abs_tendsto_zero] at hg ⊢
  have hlim := hg.const_mul (K:ℝ)
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hlim
  filter_upwards [hm] with v hv
  have he := hf.dist_le_mul _ hv _ (mem_of_mem_nhds ht)
  rw [Real.dist_eq,Real.dist_eq] at he
  simp only [Function.comp_apply,smul_eq_mul,abs_mul]
  rw [mul_left_comm (K:ℝ)]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

theorem Slow.chain_rule (h : Slow g) {v : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Icc a b))
    (hd : ∀ᵐ r, r ∈ Icc a b → HasDerivAt f (v r) r) :
    ∀ᵐ r, g r ∈ Ioo a b → HasDerivAt (f ∘ g) (scaleRate g v r) r := by
  filter_upwards [h.weighted_ae hd,h.strict.monotone.ae_differentiableAt] with r hr he
  intro hm
  rcases hr with hz|hv
  · have hg := he.hasDerivAt
    rw [hz] at hg
    rw [scaleRate,hz,zero_mul]
    exact hasDerivAt_zero_comp hf (Icc_mem_nhds hm.1 hm.2) hg
  · rw [scaleRate,mul_comm]
    exact (hv (Ioo_subset_Icc_self hm)).comp r he.hasDerivAt

end CyclicDelay
