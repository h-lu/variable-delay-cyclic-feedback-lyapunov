module

public import Delay.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {F : Law c} {U : Operators c} {x y : Curve c} {s t T K : ℝ}

abbrev origin (c : Cycle) : Window c := ⟨0, neg_nonpos.mpr c.hr.le, le_rfl⟩

theorem Solves.congr_segment (hx : Solves F x s t)
    (he : ∀ u ∈ Icc s t, segment y u = segment x u) : Solves F y s t := by
  have hv (u : ℝ) (hu : u ∈ Icc s t) : y u = x u := by
    rw [← segment_at y u, he u hu, segment_at]
  refine ⟨hx.1, fun i => ⟨(hx.2 i).1.congr ?_, ?_⟩⟩
  · rw [uIcc_of_le hx.1]
    exact fun u hu => congrArg (fun z => z i) (hv u hu).symm
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hx.2 i).2, volume.ae_ne s,
      volume.ae_ne t] with v hd hs ht
    intro hst
    rw [he v hst]
    apply (hd hst).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (hst.1.lt_of_ne hs.symm) (hst.2.lt_of_ne ht)] with u hu
    exact congrArg (fun z => z i) (hv u hu)

/-- A consistent family of histories gives a single trajectory of the original
differential equation, with no postulated backward solvability. -/
theorem Represents.entire (h : Represents (Solves F) U) (H : ℝ → History c)
    (hc : ∀ s t, s ≤ t → U t s (H s) = H t) :
    ∃ x, Entire (Solves F) x ∧ ∀ t, segment x t = H t := by
  have hc' (a : ℝ) : ∃ z : Curve c, Forward (Solves F) z a ∧ ∀ u ≥ a, H u = segment z u := by
    obtain ⟨z, _, hf, hz⟩ := h.trajectory a (H a)
    exact ⟨z,hf, fun u hu => (hc a u hu).symm.trans (hz _ hu)⟩
  have hcH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro u
    obtain ⟨z, _, hz⟩ := hc' (u-1)
    apply (continuous_segment z).continuousAt.congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds (sub_lt_self u one_pos)] with v hv
    exact hz _ hv
  let x : Curve c := ⟨fun u => H u (origin c), (continuous_eval_const _).comp hcH⟩
  have he (u : ℝ) : segment x u = H u := by
    obtain ⟨z, _, hz⟩ := hc' (u-c.r)
    apply ContinuousMap.ext
    intro θ
    change H (u+θ.val) (origin c) = _
    rw [hz (u+θ.val) (by linarith [θ.property.1]), hz u (sub_le_self _ c.hr.le)]
    exact segment_at z _
  refine ⟨x, fun a b hab => ?_, he⟩
  obtain ⟨z,hf,hz⟩ := hc' a
  exact (hf b hab).congr_segment fun u hu => (he u).trans (hz _ hu.1)

/-- Extend data at a coinitial sequence of times to an entire trajectory. -/
theorem Represents.from_past (h : Represents (Solves F) U) (a : ℕ → ℝ) (φ : ℕ → History c)
    (ha : Tendsto a atTop atBot)
    (hs : ∀ n, a (n+1) ≤ a n)
    (hc : ∀ n, U (a n) (a (n+1)) (φ (n+1)) = φ n) :
    ∃ x, Entire (Solves F) x ∧ ∀ n, segment x (a n) = φ n := by
  have hm : Antitone a := antitone_nat_of_succ_le hs
  have htrans (n m : ℕ) (hnm : n ≤ m) : U (a n) (a m) (φ m) = φ n := by
    induction m, hnm using Nat.le_induction with
    | base => exact h.initial _ _
    | succ m hnm ih => rw [← h.compose (hs m) (hm hnm), hc m, ih]
  choose j hj using fun t => (ha.eventually (eventually_le_atBot t)).exists
  let H (u : ℝ) := U u (a (j u)) (φ (j u))
  have hh (u : ℝ) (n : ℕ) (hn : a n ≤ u) : U u (a n) (φ n) = H u := by
    rcases le_total n (j u) with hnj|hjn
    · rw [← htrans n (j u) hnj, h.compose (hm hnj) hn]
    · dsimp only [H]
      rw [← htrans (j u) n hjn, h.compose (hm hjn) (hj u)]
  obtain ⟨z, hz, he⟩ := h.entire H fun u v huv =>
    (h.compose (hj u) huv _).trans (hh v (j u) ((hj u).trans huv))
  exact ⟨z,hz,fun n => by rw [he, ← hh _ n le_rfl, h.initial]⟩

def shiftCurve (x : Curve c) (T : ℝ) : Curve c :=
  ⟨fun u => x (u+T), x.continuous.comp (continuous_id.add continuous_const)⟩

theorem segment_shift (x : Curve c) (T u : ℝ) : segment (shiftCurve x T) u = segment x (u+T) := by
  apply ContinuousMap.ext
  intro θ
  change x (u+θ.val+T) = x (u+T+θ.val)
  rw [add_right_comm]

theorem LawBounds.shift (h : LawBounds F K) (hp : Function.Periodic F T)
    (hx : Solves F x (s+T) (t+T)) : Solves F (shiftCurve x T) s t := by
  apply (h.solves_iff (le_of_add_le_add_right hx.1)).mpr
  intro u hu i
  have hg : (fun v => F v (segment (shiftCurve x T) v) i) =
      fun v => F (v+T) (segment x (v+T)) i := by
    funext v
    rw [segment_shift, hp v]
  rw [hg, intervalIntegral.integral_comp_add_right (fun v => F v (segment x v) i)]
  exact hx.integral_at ⟨add_le_add_left hu.1 T, add_le_add_left hu.2 T⟩ i

theorem Represents.periodic (h : Represents (Solves F) U) (hb : LawBounds F K)
    (hp : Function.Periodic F T) (hst : s ≤ t) : U (t+T) (s+T) = U t s := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨x,hx,hf,_⟩ := h.trajectory (s+T) φ
  have hsol := hf (t+T) (add_le_add_left hst T)
  have htr := h.2 _ _ _ (hb.shift hp hsol)
  rw [segment_shift, segment_shift, hx] at htr
  rw [htr, ← hx, h.2 _ _ _ hsol]

theorem Represents.iterate (h : Represents (Solves F) U) (hb : LawBounds F K)
    (hp : Function.Periodic F T) (hT : 0 ≤ T) (s : ℝ) (n : ℕ) (φ : History c) :
    (U (s+T) s)^[n] φ = U (s+n*T) s φ := by
  induction n with
  | zero => simp [h.initial]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ,
      show s + (n+1 : ℝ)*T = (s+T)+n*T by ring]
    have hh := h.periodic hb (hp.nat_mul n) (le_add_of_nonneg_right (a := s) hT)
    rw [← hh, h.compose (le_add_of_nonneg_right (by positivity))
      (add_le_add_left (le_add_of_nonneg_right hT) _)]

end CyclicDelay
