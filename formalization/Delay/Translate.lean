module

public import Delay.UnitInverse
public import Delay.Controls

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-! Translation acts on the full law, including the envelopes and the
pointwise (possibly discontinuous) actual arguments. -/

def Arguments.shift (η : Arguments c) (h : ℝ) : Arguments c where
  read i t := η.read i (t+h) - h
  band i t := by
    have hh := η.band i (t+h)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

def Coeff.shift (q : Coeff c) (h : ℝ) : Coeff c where
  a i t := q.a i (t+h)
  b i t := q.b i (t+h)
  back i t := q.back i (t+h)

def Data.shift (d : Data c) (h : ℝ) : Data c where
  η := d.η.shift h
  ν := d.ν
  cover i t := d.cover i (t+h)
  error t := d.error (t+h)

def shiftSignal (u : Signal c) (h : ℝ) : Signal c := fun i t => u i (t+h)

variable {η ξ : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z s t ν K : ℝ} {p : Parameters} {d : Data c} {F G : Law c} {u : Signal c}

theorem ae_shift {P : ℝ → Prop} (hp : ∀ᵐ t, P t) (h : ℝ) : ∀ᵐ t, P (t+h) :=
  (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hp

theorem meas_shift {f : ℝ → ℝ} (hf : AEMeasurable f volume) (h : ℝ) :
    AEMeasurable (fun t => f (t+h)) volume :=
  hf.comp_quasiMeasurePreserving (measurePreserving_add_right volume h).quasiMeasurePreserving

theorem InRange.shift {f : ℝ → ℝ} (hf : InRange f a z) (h : ℝ) :
    InRange (fun t => f (t+h)) a z := ⟨meas_shift hf.1 h,ae_shift hf.2 h⟩

theorem BoundedBy.shift (hb : BoundedBy q b) (h : ℝ) : BoundedBy (q.shift h) b :=
  ⟨fun i => ⟨(hb.1 i).1.shift h,(hb.1 i).2.shift h⟩,fun j => (hb.2 j).shift h⟩

theorem lag_shift (η : Arguments c) (i : Row c) (h t : ℝ) :
    lag (η.shift h) i t = lag η i (t+h) := by
  change t - (η.read i (t+h) - h) = t+h-η.read i (t+h)
  ring

theorem Gated.shift (hg : Gated η q) (h : ℝ) : Gated (η.shift h) (q.shift h) := by
  intro j
  filter_upwards [ae_shift (hg j) h] with t ht
  rw [lag_shift]; exact ht

theorem Clocks.shift (hc : Clocks η) (h : ℝ) : Clocks (η.shift h) :=
  fun i => ⟨((hc i).1.comp (continuous_id.add continuous_const)).sub continuous_const,
    fun _ _ he => sub_lt_sub_right ((hc i).2 (add_lt_add_left he h)) h⟩

theorem Clocks.inverse_shift (hc : Clocks η) (h : ℝ) (i : Row c) (t : ℝ) :
    inverseClock (η.shift h) i t = inverseClock η i (t+h)-h := by
  apply ((hc.shift h) i).2.injective
  rw [(hc.shift h).right_inv]
  simp [Arguments.shift,hc.right_inv]

theorem partialClock_shift (η : Arguments c) (h : ℝ) (k : ℕ) (t : ℝ) :
    partialClock (η.shift h) k t = partialClock η k (t+h)-h := by
  induction k with
  | zero => simp [partialClock]
  | succ k ih =>
    by_cases hk : k < c.m
    · simp [partialClock,hk,ih]
      simp [Arguments.shift]
    · simp [partialClock,hk,ih]

theorem circuit_shift (η : Arguments c) (h t : ℝ) :
    circuit (η.shift h) t = circuit η (t+h)-h := by
  rw [← partialClock_circuit,← partialClock_circuit,partialClock_shift]

theorem HasModulus.shift {f ω : ℝ → ℝ} (hm : HasModulus ω f) (h : ℝ) :
    HasModulus ω (fun t => f (t+h)-h) := by
  intro s t
  simpa using hm (s+h) (t+h)

theorem Regular.shift (hr : Regular p η) (h : ℝ) : Regular p (η.shift h) := by
  refine ⟨hr.clocks.shift h,fun i => ⟨(hr.modulus i).1.shift h,?_⟩,?_⟩
  · intro s t
    rw [hr.clocks.inverse_shift,hr.clocks.inverse_shift]
    exact (hr.modulus i).2.shift h s t
  · rcases hr.kind with hi|hg
    · exact Or.inl fun i t => by simp [Arguments.shift,hi i]
    · right
      intro t
      rw [circuit_shift]; linarith [hg (t+h)]

theorem Admissible.shift (hd : Admissible p ν d) (h : ℝ) : Admissible p ν (d.shift h) := by
  have hr := hd.regular.shift h
  obtain ⟨_,_,_,hn,hν,hq,hE,hE'⟩ := hd
  refine ⟨hr.clocks,hr.modulus,hr.kind,hn,hν,fun j => ⟨(hq j).1.shift h,?_⟩,hE.shift h,?_⟩
  · intro t
    change (∫ v in d.η.read j.val (t+h)-h..t, d.cover j (v+h)) ≤ d.ν
    rw [intervalIntegral.integral_comp_add_right (d.cover j),sub_add_cancel]
    exact (hq j).2 _
  · intro t
    change (∫ v in t-c.r..t, d.error (v+h)) ≤ d.ν
    rw [intervalIntegral.integral_comp_add_right d.error,sub_add_eq_add_sub]
    exact hE' _

theorem Actual.shift (ha : Actual η ξ ν) (h : ℝ) :
    Actual (η.shift h) (ξ.shift h) ν := by
  refine fun j => ⟨(meas_shift (ha j).1 h).sub aemeasurable_const,fun t => ?_⟩
  simpa [Arguments.shift] using (ha j).2 (t+h)

theorem Permitted.shift (hq : Permitted p d q ξ) (h : ℝ) :
    Permitted p (d.shift h) (q.shift h) (ξ.shift h) :=
  ⟨hq.1.shift h,fun j => ae_shift (hq.2.1 j) h,hq.2.2.shift h⟩

theorem observe_shift (η : Arguments c) (h t : ℝ) (φ : History c) (i : Row c) :
    observe (η.shift h) t φ i = observe η (t+h) φ i := by
  unfold observe
  have he : (η.shift h).read (sender i) t - t = η.read (sender i) (t+h) - (t+h) := by
    simp only [Arguments.shift]; ring
  exact Prod.ext rfl (congrArg (fun θ : Window c => φ θ (sender i)) (Subtype.ext he))

theorem rhs_shift (η : Arguments c) (q : Coeff c) (h t : ℝ) :
    rhs (q.shift h) (η.shift h) t = rhs q η (t+h) := by
  funext φ i
  rw [rhs,observe_shift]
  rfl

theorem LawBounds.translate (hg : LawBounds G K) (h : ℝ) (he : ∀ t, G t = F (t+h))
    (hx : Solves F x (s+h) (t+h)) : Solves G (shiftCurve x h) s t := by
  apply (hg.solves_iff (le_of_add_le_add_right hx.1)).mpr
  intro u hu i
  simp only [segment_shift,he]
  rw [intervalIntegral.integral_comp_add_right (fun v => F v (segment x v) i)]
  exact hx.integral_at ⟨add_le_add_left hu.1 h, add_le_add_left hu.2 h⟩ i

theorem ExactOn.translate (h : ℝ) (hx : ExactOn η q b x (s+h) (t+h)) :
    ExactOn (η.shift h) (q.shift h) b (shiftCurve x h) s t :=
  ⟨hx.clocks.shift h,hx.bounds.shift h,hx.gate.shift h,
    ((hx.bounds.shift h).lawBounds fun j => ((hx.clocks.shift h) j).1.aemeasurable).translate h
      (rhs_shift η q h) hx.sol⟩

theorem ExactOn.scale (hx : ExactOn η q b x a z) (α : ℝ) :
    ExactOn η q b (α • x) a z :=
  ⟨hx.clocks,hx.bounds,hx.gate,hx.sol.smul (rhs_linear _ _) α⟩


end CyclicDelay
