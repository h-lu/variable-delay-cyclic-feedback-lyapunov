module

public import Delay.Geometry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

/-- The terminal count on an entire orbit with arbitrarily late adjacent zeros
cannot be finite anywhere. There is no boundedness hypothesis on the past. -/
theorem lateZeros_infinite {S : Evolution c} {η : Arguments c} {x : Curve c}
    (hx : Entire S x) (hz : LateZeros η x)
    {V : Index c} (hm : Nonincrease S V) (hd : ∃ D, 0 < D ∧ Drop S η V D) :
    ∀ t, V t (segment x t) = ⊤ := by
  obtain ⟨D, hD, drop⟩ := hd
  let f := fun s => V s (segment x s)
  obtain ⟨_, ⟨s, rfl⟩, hmin⟩ := wellFounded_lt.has_min (range f) (range_nonempty _)
  intro t
  by_contra h
  have hs : f s < ⊤ := lt_of_le_of_lt
    (le_of_not_gt (hmin (f t) (mem_range_self t))) (lt_top_iff_ne_top.mpr h)
  obtain ⟨b, hsb, hb, hadj⟩ := hz (s + D)
  have h₁ : s ≤ b-D := by linarith
  have h₂ : b-D ≤ b := sub_le_self _ hD.le
  have hfin := lt_of_le_of_lt (hm x s b (hx s b (h₁.trans h₂))) hs
  have hlt := drop x b (hx _ _ h₂) hb hfin hadj
  exact hmin (f b) (mem_range_self b) (hlt.trans_le (hm x s _ (hx _ _ h₁)))

/-- Repeated zeros on one bounded-past trajectory exclude every candidate,
including discontinuous and time-dependent ones. -/
theorem lateZeros_no_basic {S : Evolution c} {η : Arguments c} {x : Curve c}
    (hx : Entire S x) (hb : BackwardBounded x) (hz : LateZeros η x) :
    ¬ ∃ V, Basic S η V := by
  rintro ⟨V, hm, hf, hd⟩
  exact (hf x hx hb 0).ne (lateZeros_infinite hx hz hm hd 0)

theorem graphFailure_of_orbit {η : Arguments c} {J : Set (Link c)} {q : Coeff c}
    (hq : OfPattern J q) (hcont : ∀ i, Continuous (q.a i) ∧ Continuous (q.b i))
    (hback : ∀ j, Continuous (q.back j))
    (hpos : ∀ j ∈ J, ∃ a : ℝ, 0 < a ∧ ∀ t, a ≤ q.back j t)
    {x : Curve c} (hx : Entire (Solves (rhs q η)) x)
    (hb : ∃ K : ℝ, ∀ t, ‖x t‖ ≤ K) (hz : LateZeros η x) :
    GraphFailure η J := by
  have hbb : BackwardBounded x := by
    obtain ⟨K,hK⟩ := hb
    exact ⟨K, fun t _ => hK t⟩
  exact ⟨q, hq, hcont, hback, hpos, lateZeros_no_basic hx hbb hz, x, hx, hb, hz⟩

theorem GraphFailure.not_universal {η : Arguments c} {J : Set (Link c)}
    (h : GraphFailure η J) : ¬ Universal η J := by
  obtain ⟨q, hq, _, _, _, hn, _⟩ := h
  exact fun hu => hn (hu q hq)

theorem lateZeros_of_multiples {η : Arguments c} {x : Curve c}
    (hn : ∀ t, segment x t ≠ 0) {h : ℝ} (hh : 0 < h)
    (hz : ∀ n : ℤ, Adjacent η (n*h) (segment x (n*h))) : LateZeros η x := by
  intro L
  obtain ⟨n, hL⟩ := exists_int_ge (L / h)
  exact ⟨n*h, (div_le_iff₀ hh).mp hL, hn _, hz n⟩

theorem decayingWitness_of_orbit {q : Coeff c} {η : Arguments c} {x : Curve c}
    (hx : Entire (Solves (rhs q η)) x)
    (ha : AnalyticOnNhd ℝ (fun t => x t) univ)
    (hb : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ C * Real.exp (-α * t))
    (hn : ∀ t, segment x t ≠ 0) {h : ℝ} (hh : 0 < h)
    (hz : ∀ n : ℤ, Adjacent η (n*h) (segment x (n*h))) :
    DecayingWitness q η :=
  ⟨x, hx, ha, hb, hn, ⟨h,hh,hz⟩,
    fun _ hm hd => lateZeros_infinite hx (lateZeros_of_multiples hn hh hz) hm hd⟩

theorem DecayingWitness.not_full {q : Coeff c} {η : Arguments c}
    (h : DecayingWitness q η) : ¬ ∃ V, FullIndex q η V := by
  obtain ⟨x, _, _, _, _, _, hinf⟩ := h
  rintro ⟨V, _, _, _, hf, hm, D, hD, hd, _⟩
  obtain ⟨n, _, hn⟩ := hf 0 (segment x 0)
  exact ENat.natCast_ne_top n (hn.symm.trans (hinf V hm ⟨D,hD,hd⟩ 0))

theorem Endpoints.drop_both {S : Evolution c} {η ξ : Arguments c} {V : Index c}
    {D γ : ℝ} (hγ : 0 < γ) (hm : Nonincrease S V)
    (he : Endpoints S V η ξ D γ) :
    Drop S η V D ∧ Drop S ξ V D := by
  have both (x : Curve c) (t : ℝ) (hs : S x (t-D) t) (hn : segment x t ≠ 0)
      (hf : V t (segment x t) < ⊤) (hz : Adjacent η t (segment x t) ∨ Adjacent ξ t (segment x t)) :
      V t (segment x t) < V (t-D) (segment x (t-D)) := by
    refine lt_of_le_of_ne (hm x _ _ hs) ?_
    intro h
    have sep := (he x t ⟨hs, hn, h.symm, hf⟩).2
    have hp := mul_pos hγ (norm_pos_iff.mpr hn)
    rcases hz with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact (hp.trans_le (sep i).1).ne' (by rw [hi, norm_zero])
    · exact (hp.trans_le (sep i).2).ne' (by rw [hi, norm_zero])
  exact ⟨fun x t hs hn hf hz => both x t hs hn hf (.inl hz),
         fun x t hs hn hf hz => both x t hs hn hf (.inr hz)⟩

end CyclicDelay
