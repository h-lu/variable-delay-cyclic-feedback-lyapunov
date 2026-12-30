module

public import Delay.Gate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {η : Arguments c} {J : Set (Link c)} {j : Row c} {a h b : ℝ}

theorem Arguments.read_le (η : Arguments c) (j : Row c) (t : ℝ) : η.read j t ≤ t :=
  sub_nonpos.mp (η.band j t).2

theorem Arguments.read_ge (η : Arguments c) (j : Row c) (t : ℝ) : t - c.r ≤ η.read j t := by
  linarith [(η.band j t).1]

/-- Pointwise convergence used below comes from the same vector return sequence. -/
theorem Recurrent.returns (hr : Recurrent η) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ ∀ t j,
      Tendsto (fun n => lag η j (t + s n)) atTop (𝓝 (lag η j t)) := by
  obtain ⟨s,hs,h⟩ := hr
  refine ⟨s,hs,fun t j => ?_⟩
  exact tendsto_pi_nhds.mp (h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)) j

theorem Recurrent.read_returns (hr : Recurrent η) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ ∀ t j,
      Tendsto (fun n => η.read j (t + s n) - s n) atTop (𝓝 (η.read j t)) := by
  obtain ⟨s,hs,h⟩ := hr.returns
  refine ⟨s,hs,fun t j => ?_⟩
  have hi := (tendsto_const_nhds (x := t)).sub (h t j)
  simp only [lag, sub_sub_cancel] at hi
  exact hi.congr' (Eventually.of_forall fun _ => by ring)

/-- An unbounded collection of possible anchor times for a prescribed pulse. -/
def OftenLate (P : ℝ → Prop) : Prop := ∀ L : ℝ, ∃ t ≥ L, P t

theorem OftenLate.select {P : ℝ → Prop} (hp : OftenLate P) (B : ℝ) :
    ∃ z : ℕ → ℝ, (∀ n, P (z n)) ∧ (∀ n, z n + B ≤ z (n+1)) := by
  choose next hn using hp
  let z : ℕ → ℝ := Nat.rec (next 0) (fun _ t => next (t + B))
  refine ⟨z, ?_, fun n => (hn _).1⟩
  rintro (_|n)
  · exact (hn 0).2
  · exact (hn _).2

theorem late_lag (hc : ZeroOrPositive η ∨ Recurrent η)
    (hp : ∃ t, 0 < lag η j t) : ∃ a, 0 < a ∧ OftenLate (fun t => a ≤ lag η j t) := by
  obtain ⟨t,ht⟩ := hp
  rcases hc with hz|hr
  · rcases hz j with h|⟨a,ha,he⟩
    · exact False.elim (ht.ne' (h t))
    · exact ⟨a,ha,fun L => ⟨L, le_rfl, he _⟩⟩
  · obtain ⟨s,hs,h⟩ := hr.returns
    refine ⟨lag η j t / 2, half_pos ht, fun L => ?_⟩
    obtain ⟨n,hn,hn'⟩ := ((tendsto_atTop_add_const_left _ t hs).eventually (eventually_ge_atTop L)
      |>.and ((h t j).eventually_const_lt (half_lt_self ht))).exists
    exact ⟨_,hn,hn'.le⟩

/-- At t the row preceding j will see the zero at η_j(t). The margin ensures
a fixed amount of negative input on an interval to the right of that zero. -/
structure SingleSlot (η : Arguments c) (j : Row c) (h t : ℝ) : Prop where
  gap : η.read j t + 4*h ≤ t
  before : η.read j (η.read j t + 4*h) ≤ η.read j t - 2*h

theorem single_slots (hη : Clocks η) (hc : ZeroOrPositive η ∨ Recurrent η)
    (hp : ∃ t, 0 < lag η j t) : ∃ h, 0 < h ∧ OftenLate (SingleSlot η j h) := by
  obtain ⟨a,ha,h⟩ := late_lag hc hp
  refine ⟨a/8, by positivity, fun L => ?_⟩
  obtain ⟨T,hT,hc'⟩ := h L
  let t := inverseClock η j (η.read j T + a/4)
  have ht : η.read j t = η.read j T + a/4 := hη.right_inv _ _
  have hlt : T < t := (hη j).2.lt_iff_lt.mp (by linarith)
  unfold lag at hc'
  have he : η.read j t + 4*(a/8) ≤ T := by linarith
  exact ⟨t, hT.trans hlt.le, he.trans hlt.le,
    ((hη j).2.monotone he).trans (by linarith)⟩

/-- Positive two-row schedule. Here v is t₀, t is u₁, u₀ = η_j(v), w = η₀(t).
Only the evaluations that constrain the pulse and its two corrections occur. -/
structure DoubleSlot (η : Arguments c) (j : Row c) (h b v t : ℝ) : Prop where
  early : η.read (first c) t + 2*h ≤ v
  late : v + 2*h ≤ t
  pre : η.read j (η.read (first c) t + h) ≤ η.read j v - b
  mid : η.read j v + b ≤ η.read j (t+h)
  post : η.read j (t+2*h) ≤ t-b
  other : η.read (first c) (v+h) ≤ η.read (first c) t - h

def DoubleSlots (η : Arguments c) (j : Row c) : Prop :=
  ∃ h b, 0 < h ∧ 0 < b ∧ b ≤ h ∧ OftenLate (fun t => ∃ v, DoubleSlot η j h b v t)

/-- A bounded lag forces an increment of at least h/2 on some h-cell arbitrarily late. -/
theorem late_increment (η : Arguments c) (j : Row c) (hh : 0 < h) :
    OftenLate (fun u => η.read j u + h/2 ≤ η.read j (u+h)) := by
  intro L
  by_contra! hneg
  have hsum (n : ℕ) : η.read j (L+n*h) ≤ η.read j L + n*(h/2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hi := hneg (L+n*h) (le_add_of_nonneg_right (by positivity))
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*c.r/h)
  linarith [hsum n,η.read_ge j (L+n*h),η.read_le j L,(div_lt_iff₀ hh).mp hn]

theorem late_midpoint (hη : Clocks η) (j : Row c) (hh : 0 < h) :
    OftenLate (fun v => η.read j (v-h) ≤ η.read j v - h/4 ∧
      η.read j v + h/4 ≤ η.read j (v+h)) := by
  intro L
  obtain ⟨u,hu,he⟩ := late_increment η j hh L
  let v := inverseClock η j ((η.read j u + η.read j (u+h))/2)
  have hv : η.read j v = (η.read j u + η.read j (u+h))/2 := hη.right_inv _ _
  have hlo : u ≤ v := (hη j).2.le_iff_le.mp (by linarith)
  have hhi : v ≤ u+h := (hη j).2.le_iff_le.mp (by linarith)
  exact ⟨v,hu.trans hlo,
    ((hη j).2.monotone (show v-h ≤ u by linarith)).trans (by linarith),
    le_trans (by linarith : η.read j v + h/4 ≤ η.read j (u+h))
      ((hη j).2.monotone (by linarith))⟩

theorem double_uniform (hη : Clocks η) (ha : 0 < a)
    (hj : ∀ t, a ≤ lag η j t) (h₀ : ∀ t, a ≤ lag η (first c) t) : DoubleSlots η j := by
  let h := a/4
  have hh : 0 < h := by unfold h; positivity
  refine ⟨h,h/4,hh,by positivity, by linarith, fun L => ?_⟩
  obtain ⟨v,hv,hm,hp⟩ := late_midpoint hη j hh L
  let t := inverseClock η (first c) (v-2*h)
  have ht : η.read (first c) t = v-2*h := hη.right_inv _ _
  unfold lag at hj h₀
  have ha' : a = 4*h := by unfold h; ring
  have hl : v + 2*h ≤ t := by linarith [h₀ t]
  refine ⟨t,by linarith,v,by linarith,hl,?_,?_,?_,?_⟩
  · rwa [ht, show v-2*h+h = v-h by ring]
  · exact hp.trans ((hη j).2.monotone (by linarith))
  · linarith [hj (t+2*h)]
  · linarith [h₀ (v+h)]

/-- No modulus is needed here. Fix the translates of t₀ and u₁, and
bound the moving argument w+h by the translate of a third point z. -/
theorem double_recurrent (hη : Clocks η) (hr : Recurrent η) {t : ℝ}
    (hj : 0 < lag η j t) (h₀ : 0 < lag η (first c) t) : DoubleSlots η j := by
  let i := first c
  have h₁ : η.read j t < t := sub_pos.mp hj
  have h₂ : η.read i t < t := sub_pos.mp h₀
  obtain ⟨v,hv,hvt⟩ := exists_between h₂
  obtain ⟨z,hz,hzv⟩ := exists_between hv
  have hs₁ : ∀ᶠ r : ℝ in 𝓝 0, η.read i t + r < z :=
    (continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const (by simpa)
  have hs₂ : ∀ᶠ r : ℝ in 𝓝 0, η.read i t + 2*r < v :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_lt
      continuousAt_const (by simpa)
  have hs₃ : ∀ᶠ r : ℝ in 𝓝 0, v + 2*r < t :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_lt
      continuousAt_const (by simpa)
  have hs₄ : ∀ᶠ r : ℝ in 𝓝 0, η.read j (t+2*r) < t :=
    ((hη j).1.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
      |>.eventually_lt continuousAt_const (by simpa using h₁)
  have hs₅ : ∀ᶠ r : ℝ in 𝓝 0, η.read i (v+r) + r < η.read i t :=
    (((hη i).1.comp (continuous_const.add continuous_id)).add continuous_id).continuousAt
      |>.eventually_lt continuousAt_const (by simpa using (hη i).2 hvt)
  obtain ⟨h,hh,he,he',hl,hu,ho⟩ :=
    (hs₁.and (hs₂.and (hs₃.and (hs₄.and hs₅)))).exists_gt
  have hm := (hη j).2 hzv
  have hm' := (hη j).2 (hvt.trans (lt_add_of_pos_right _ hh))
  obtain ⟨b,hb,hb'⟩ := exists_between (show 0 <
    min h (min (η.read j v - η.read j z)
      (min (η.read j (t+h) - η.read j v) (t - η.read j (t+2*h)))) from
        lt_min hh (lt_min (sub_pos.mpr hm) (lt_min (sub_pos.mpr hm') (sub_pos.mpr hu))))
  simp only [lt_min_iff] at hb'
  obtain ⟨s,hs,hs'⟩ := hr.read_returns
  refine ⟨h,b,hh,hb,hb'.1.le,fun L => ?_⟩
  have he₁ := ((hs' t i).add_const h).eventually_lt_const he
  have he₂ := ((hs' t i).add_const (2*h)).eventually_lt_const he'
  have he₃ := ((hs' z j).add_const b).eventually_lt (hs' v j) (by linarith [hb'.2.1])
  have he₄ := ((hs' v j).add_const b).eventually_lt (hs' (t+h) j) (by linarith [hb'.2.2.1])
  have he₅ := ((hs' (t+2*h) j).add_const b).eventually_lt_const
    (show η.read j (t+2*h)+b < t by linarith [hb'.2.2.2])
  have he₆ := ((hs' (v+h) i).add_const h).eventually_lt (hs' t i) ho
  obtain ⟨n,hL,n₁,n₂,n₃,n₄,n₅,n₆⟩ :=
    (((tendsto_atTop_add_const_left _ t hs).eventually (eventually_ge_atTop L)).and
      (he₁.and (he₂.and (he₃.and (he₄.and (he₅.and he₆)))))).exists
  refine ⟨t+s n,hL,v+s n,?_,?_,?_,?_,?_,?_⟩
  · change η.read i _ + _ ≤ _
    linarith
  · linarith
  · have hle : η.read i (t+s n)+h ≤ z+s n := by linarith
    exact ((hη j).2.monotone hle).trans (by linarith)
  · rw [add_right_comm t]
    linarith
  · rw [add_right_comm t]
    linarith
  · change η.read i _ ≤ η.read i _ - h
    rw [add_right_comm v]
    linarith

theorem double_slots (hη : Clocks η) (hc : ZeroOrPositive η ∨ Recurrent η)
    {t : ℝ} (hj : 0 < lag η j t) (h₀ : 0 < lag η (first c) t) : DoubleSlots η j := by
  rcases hc with hz|hr
  · rcases hz j with he|⟨a,ha,ha'⟩
    · exact False.elim (hj.ne' (he _))
    rcases hz (first c) with he|⟨b,hb,hb'⟩
    · exact False.elim (h₀.ne' (he _))
    exact double_uniform hη (lt_min ha hb) (fun u => (min_le_left _ _).trans (ha' u))
      (fun u => (min_le_right _ _).trans (hb' u))
  · exact double_recurrent hη hr hj h₀

theorem forbidden_slots (hη : Clocks η) (hc : ZeroOrPositive η ∨ Recurrent η)
    (hf : ¬GraphCondition η J) :
    ∃ j ∈ J, ((¬ (c.m = 2 ∧ c.δ = 1)) ∧ ∃ h, 0 < h ∧ OftenLate (SingleSlot η j.val h)) ∨
      ((c.m = 2 ∧ c.δ = 1) ∧ DoubleSlots η j.val) := by
  unfold GraphCondition at hf
  obtain ⟨j,hj⟩ := not_forall.mp hf
  obtain ⟨hj,h⟩ := not_imp.mp hj
  refine ⟨j,hj,?_⟩
  split at h
  · next hm =>
    obtain ⟨u,hu⟩ := not_forall.mp h
    have he := mul_ne_zero_iff.mp hu
    exact .inr ⟨hm,double_slots hη hc ((lag_range _ _ u).1.lt_of_ne he.1.symm)
      ((lag_range _ _ u).1.lt_of_ne he.2.symm)⟩
  · next hm =>
    obtain ⟨u,hu⟩ := not_forall.mp h
    exact .inl ⟨hm,single_slots hη hc ⟨u,(lag_range _ _ u).1.lt_of_ne (Ne.symm hu)⟩⟩

end CyclicDelay
