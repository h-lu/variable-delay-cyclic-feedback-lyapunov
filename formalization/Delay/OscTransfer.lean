module

public import Delay.AlignedCode

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

variable {f g y : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {a z u v s t K C τ : ℝ}
  {n i : ℕ} {x Y : Vec}

/-- An increment of a prescribed sign supplies an interior sample of
the next component. Its lower bound uses only the upper density. -/
theorem Flux.sample (h : Flux K φ f) (he : RateEq a z y (fun t => f t*g t))
    (ha : a ≤ u) (hu : u < v) (hz : v ≤ z)
    (hc : 0 < C) (hi : C ≤ τ*(y v-y u)) :
    ∃ r ∈ Ioo u v, 0 < τ*g r ∧ C < 2*K*(v-u)*(τ*g r) := by
  have hk := h.pos
  have hd := sub_pos.mpr hu
  let B := C/(2*(v-u))
  have hb : 0 ≤ B := by unfold B; positivity
  by_contra! hn
  have h' := he.restrict ha hu.le hz
  have hh : τ * (y v - y u) ≤ (v-u)*B := by
    rw [← h'.integral hu.le,← intervalIntegral.integral_const_mul]
    have hm : (∫ r in u..v, τ*(f r*g r)) ≤ ∫ _r in u..v, B := by
      apply intervalIntegral.integral_mono_ae_restrict hu.le
        ((h'.integrable hu.le).const_mul _) intervalIntegrable_const
      change ∀ᵐ r ∂volume.restrict (Icc u v), τ*(f r*g r) ≤ B
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h.range.2,volume.ae_ne u,volume.ae_ne v] with r hr hl hr'
      intro hv
      rw [mul_left_comm]
      rcases le_or_gt (τ*g r) 0 with hneg|hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos hr.1 hneg).trans hb
      apply (mul_le_mul_of_nonneg_right hr.2 hpos.le).trans
      apply (le_div_iff₀ (by positivity : 0 < 2*(v-u))).mpr
      linarith only [hn r ⟨hv.1.lt_of_ne hl.symm,hv.2.lt_of_ne hr'⟩ hpos]
    rwa [intervalIntegral.integral_const,smul_eq_mul] at hm
  have ht : (v-u)*B = C/2 := by unfold B; field_simp
  linarith

theorem Flux.osc (h : Flux K φ f) (he : RateEq a z y (fun t => f t*g t))
    (ht : t ∈ Ioo a z) (hy : Osc y t) (hc : Continuous y) : Osc g t := by
  have hz := hy.zero hc
  rcases hy with hl|hr
  · left
    intro u hu σ hσ
    obtain ⟨v,hv,hv'⟩ := hl _ (max_lt hu ht.1) (-σ) (by rw [abs_neg,hσ])
    obtain ⟨r,hrr,hp,_⟩ := h.sample he ((le_max_right _ _).trans hv.1.le)
      hv.2 ht.2.le hv' (τ := σ) (by rw [hz,zero_sub,mul_neg,neg_mul])
    exact ⟨r,⟨((le_max_left _ _).trans_lt hv.1).trans hrr.1,hrr.2⟩,hp⟩
  · right
    intro u hu σ hσ
    obtain ⟨v,hv,hv'⟩ := hr _ (lt_min hu ht.2) _ hσ
    obtain ⟨r,hrr,hp,_⟩ := h.sample he ht.1.le hv.1
      (hv.2.le.trans (min_le_right _ _)) hv' (τ := σ) (by rw [hz,sub_zero])
    exact ⟨r,⟨hrr.1,hrr.2.trans (hv.2.trans_le (min_le_left _ _))⟩,hp⟩

theorem Ladder.osc (h : Ladder n a z K φ x Y)
    (ht : t ∈ Ioo a z) (ho : Osc (x 0) t) (hi : i ≤ n) : Osc (Y i) t := by
  induction i with
  | zero =>
    obtain ⟨g,hg,he⟩ := h.start
    apply ho.transfer (OrderIso.refl ℝ) 1 abs_one
    intro v τ _ hv
    rw [OrderIso.refl_apply,he,mul_one,mul_left_comm]
    exact mul_pos (hg.pos _) hv
  | succ i ih =>
    obtain ⟨f,hf,he⟩ := h.step i hi
    exact hf.osc he ht (ih (by omega)) (h.cont _ (by omega))

theorem Ladder.zeros (h : Ladder n a z K φ x Y)
    (ht : t ∈ Ioo a z) (ho : Osc (x 0) t) : ∀ i < n, x i t = 0 := by
  apply (h.norm.zero_iff t).mpr
  exact fun i hi => (h.osc ht ho hi.le).zero (h.cont _ hi.le)

end Chain

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c} {s : ℝ}

def Clocks.circuitIso (hη : Clocks η) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ hη.circuit_strict (by
    rw [show circuit η = partialClock η c.m from funext fun _ => (partialClock_circuit _ _).symm]
    exact (hη.partial_iso c.m).2)

def coord₀ (x : Curve c) (s : ℝ) := x s (first c)

theorem osc_parameter (hη : Clocks η) (ho : Osc (coord₀ x) s) :
    Osc (Chain.vector hη x 0) (clockSum η s) := by
  apply ho.transfer hη.total 1 abs_one
  intro u τ _ hu
  rw [mul_one]
  change 0 < τ*Chain.vector hη x (first c).val (clockSum η u)
  rw [Chain.vector_at]
  exact hu

theorem osc_circuit (hη : Clocks η) (ho : Osc (Chain.vector hη x c.m) (clockSum η s)) :
    Osc (coord₀ x) (circuit η s) := by
  let ρ := hη.total.symm.trans hη.circuitIso
  have he (r : ℝ) : ρ (clockSum η r) = circuit η r :=
    congrArg hη.circuitIso (hη.total.symm_apply_apply r)
  rw [← he s]
  apply ho.transfer ρ c.δ (delta_modulus c)
  intro w τ _ hw
  obtain ⟨u,rfl⟩ := hη.clockSum_onto w
  rw [Chain.vector_end,← mul_assoc] at hw
  rw [he]
  exact hw

structure ExactEntire (η : Arguments c) (q : Coeff c) (b : Bounds) (x : Curve c) : Prop where
  clocks : Clocks η
  bounds : BoundedBy q b
  gate : Gated η q
  sol : Entire (Solves (rhs q η)) x

theorem ExactEntire.on_interval (h : ExactEntire η q b x) {a z : ℝ} (ha : a ≤ z) :
    ExactOn η q b x a z := ⟨h.clocks,h.bounds,h.gate,h.sol _ _ ha⟩

theorem ExactEntire.osc_zeros (h : ExactEntire η q b x) (ho : Osc (coord₀ x) s) :
    alignedVector η x s = 0 ∧ Osc (coord₀ x) (circuit η s) := by
  let u := s-1
  let v := s+1
  have hu : u < s := by unfold u; linarith
  have hv : s < v := by unfold v; linarith
  obtain ⟨P,hP⟩ := Chain.reduction c b (v-u)
  have hx := h.on_interval ((circuit_band η u).2.trans (hu.trans hv).le)
  obtain ⟨y,hy⟩ := hP.2 hx le_rfl (hu.trans hv).le le_rfl le_rfl
  have ht := show clockSum η s ∈ Ioo (clockSum η u) (clockSum η v) from
    ⟨h.clocks.clockSum_strict hu,h.clocks.clockSum_strict hv⟩
  have hp := osc_parameter h.clocks ho
  constructor
  · funext i
    rw [← Chain.vector_at h.clocks]
    exact hy.zeros ht hp _ i.isLt
  · have hlast := hy.osc ht hp le_rfl
    rw [funext hy.stop] at hlast
    exact osc_circuit h.clocks hlast

end CyclicDelay
