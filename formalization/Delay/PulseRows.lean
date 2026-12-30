module

public import Delay.Slots

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

/-- Bounded continuous scalar signals on the whole real line. -/
structure BC (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ M : ℝ, ∀ t, |f t| ≤ M

def Positive (f : ℝ → ℝ) : Prop := ∃ a : ℝ, 0 < a ∧ ∀ t, a ≤ f t

variable {f g : ℝ → ℝ}

theorem BC.upper (h : BC f) : ∃ M : ℝ, 0 < M ∧ ∀ t, |f t| ≤ M := by
  obtain ⟨m,hm⟩ := h.bound
  exact ⟨max 1 m, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun t => (hm t).trans (le_max_right _ _)⟩

theorem const_bc (a : ℝ) : BC (fun _ => a) :=
  ⟨continuous_const, ⟨|a|,fun _ => le_rfl⟩⟩

theorem BC.comp (hf : BC f) (hg : Continuous g) : BC (fun t => f (g t)) := by
  obtain ⟨M,hM⟩ := hf.bound
  exact ⟨hf.cont.comp hg, M, fun t => hM _⟩

theorem BC.neg (hf : BC f) : BC (fun t => -f t) := by
  obtain ⟨M,hM⟩ := hf.bound
  exact ⟨hf.cont.neg, M, fun t => by rw [abs_neg]; exact hM _⟩

theorem BC.add (hf : BC f) (hg : BC g) : BC (fun t => f t + g t) := by
  obtain ⟨M,hM⟩ := hf.bound
  obtain ⟨N,hN⟩ := hg.bound
  exact ⟨hf.cont.add hg.cont, M+N, fun t =>
    (abs_add_le _ _).trans (add_le_add (hM t) (hN t))⟩

theorem BC.sub (hf : BC f) (hg : BC g) : BC (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem BC.mul (hf : BC f) (hg : BC g) : BC (fun t => f t * g t) := by
  obtain ⟨M,hp,hM⟩ := hf.upper
  obtain ⟨N,hN⟩ := hg.bound
  refine ⟨hf.cont.mul hg.cont, M*N, fun t => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM _) (hN _) (abs_nonneg _) hp.le

theorem BC.max (hf : BC f) (hg : BC g) : BC (fun t => max (f t) (g t)) := by
  obtain ⟨M,hM⟩ := hf.bound
  obtain ⟨N,hN⟩ := hg.bound
  exact ⟨hf.cont.max hg.cont, Max.max M N, fun t =>
    abs_max_le_max_abs_abs.trans (max_le_max (hM t) (hN t))⟩

theorem BC.div (hf : BC f) (hg : Continuous g) {a : ℝ} (ha : 0 < a)
    (hp : ∀ t, a ≤ g t) : BC (fun t => f t / g t) := by
  obtain ⟨M,hpos,hM⟩ := hf.upper
  refine ⟨hf.cont.div hg (fun t => (ha.trans_le (hp t)).ne'), M/a, fun t => ?_⟩
  rw [abs_div]
  exact div_le_div₀ hpos.le (hM _) ha ((hp t).trans (le_abs_self _))

theorem BC.uniform {ι : Type} [Finite ι] {x : ι → ℝ → ℝ} (h : ∀ i, BC (x i)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i t, |x i t| ≤ M := by
  choose m hm using fun i => (h i).bound
  obtain ⟨M,hM⟩ := Finite.exists_le m
  exact ⟨Max.max 1 M, le_max_left _ _, fun i t => (hm i t).trans
    ((hM i).trans (le_max_right _ _))⟩

theorem Positive.uniform {ι : Type} [Finite ι] {x : ι → ℝ → ℝ} (h : ∀ i, Positive (x i)) :
    ∃ β : ℝ, 0 < β ∧ ∀ i t, β ≤ x i t := by
  choose a ha ha' using h
  obtain ⟨b,hb⟩ := Finite.exists_ge (fun i => (⟨a i,ha i⟩ : Ioi (0:ℝ)))
  exact ⟨b,b.property, fun i t => (show b.val ≤ a i from hb i).trans (ha' i t)⟩

def Active (J : Set (Link c)) (i : Row c) : Prop := ∃ j ∈ J, j.val = i

theorem Active.nonzero {J : Set (Link c)} {i : Row c} (h : Active J i) : i.val ≠ 0 := by
  obtain ⟨j,_,rfl⟩ := h
  exact j.property

theorem active_iff (J : Set (Link c)) (j : Link c) : Active J j.val ↔ j ∈ J := by
  constructor
  · rintro ⟨k,hk,he⟩
    exact (Subtype.ext he : k = j) ▸ hk
  · exact fun hj => ⟨j,hj,rfl⟩

def AdmitsRow (η : Arguments c) (J : Set (Link c)) (x : Signal c) (i : Row c) : Prop :=
  ∃ a b d : ℝ → ℝ, BC a ∧ BC b ∧ BC d ∧ Positive b ∧
    (if Active J i then Positive d else ∀ t, d t = 0) ∧
    ∀ t, HasDerivAt (x i) (a t * x i t + d t * x (previous i) t +
      rowSign i * b t * x (sender i) (η.read (sender i) t)) t

def path {x : Signal c} (hx : ∀ i, BC (x i)) : Curve c :=
  ⟨fun t i => x i t, continuous_pi fun i => (hx i).cont⟩

theorem path_bounded {x : Signal c} (hx : ∀ i, BC (x i)) :
    ∃ K : ℝ, ∀ t, ‖path hx t‖ ≤ K := by
  obtain ⟨M,hM,he⟩ := BC.uniform hx
  exact ⟨M, fun t => (pi_norm_le_iff_of_nonneg (zero_le_one.trans hM)).mpr
    (fun i => he i t)⟩

theorem graph_failure_of_rows {η : Arguments c} {J : Set (Link c)} {x : Signal c}
    (hη : Clocks η) (hx : ∀ i, BC (x i)) (hr : ∀ i, AdmitsRow η J x i)
    (hz : LateZeros η (path hx)) : GraphFailure η J := by
  choose a b d ha hb hd hp hs hder using hr
  let q : Coeff c := ⟨a,b,fun j => d j.val⟩
  have hu (i : Row c) (h : Active J i) : Positive (d i) := by
    simpa only [h, ite_true] using hs i
  have hv (i : Row c) (h : ¬Active J i) : ∀ t, d i t = 0 := by
    simpa only [h, ite_false] using hs i
  have hs' : Supported J q := fun j hj =>
    Eventually.of_forall (hv _ (mt (active_iff J j).mp hj))
  obtain ⟨A,hA,hA'⟩ := BC.uniform ha
  obtain ⟨B,_,hB'⟩ := BC.uniform hb
  obtain ⟨D,_,hD'⟩ := BC.uniform hd
  obtain ⟨β,hβ,hβ'⟩ := Positive.uniform hp
  let M := max A (max B D)
  have hma : A ≤ M := le_max_left _ _
  have hmb : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hmd : D ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let bd : Bounds := ⟨M,β,hA.trans hma,hβ,(hβ' (first c) 0).trans
    ((le_abs_self _).trans ((hB' _ _).trans hmb))⟩
  have hbd : BoundedBy q bd := by
    refine ⟨fun i => ⟨⟨(ha i).cont.aemeasurable,Eventually.of_forall fun t =>
      abs_le.mp ((hA' i t).trans hma)⟩,
      ⟨(hb i).cont.aemeasurable,Eventually.of_forall fun t =>
        ⟨hβ' i t,(le_abs_self _).trans ((hB' i t).trans hmb)⟩⟩⟩,
      fun j => ⟨(hd _).cont.aemeasurable,Eventually.of_forall fun t =>
        ⟨?_,(le_abs_self _).trans ((hD' _ _).trans hmd)⟩⟩⟩
    change 0 ≤ d j.val t
    by_cases hh : Active J j.val
    · obtain ⟨_,hm,h'⟩ := hu _ hh
      exact hm.le.trans (h' t)
    · rw [hv _ hh]
  apply graphFailure_of_orbit (q := q) ⟨hs',bd,hbd⟩ (fun i => ⟨(ha i).cont,(hb i).cont⟩)
    (fun j => (hd _).cont) (fun j hj => hu _ ((active_iff J j).mpr hj)) _
    (path_bounded hx) hz
  have hg (v : ℝ) (i : Row c) :
      HasDerivAt (fun t => path hx t i) (rhs q η v (segment (path hx) v) i) v := by
    have he : reverseTerm q v (path hx v) i = d i v * x (previous i) v := by
      unfold reverseTerm
      split
      · next hi =>
        rw [hv i (fun h => h.nonzero hi),zero_mul]
      · rfl
    simp only [rhs, segment_at, segment_read, he]
    exact hder _ _
  intro s t hst
  have h := hbd.lawBounds hη.measurable
  apply (h.solves_iff hst).mpr
  intro u _ i
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hg v i) (h.integrable (path hx) i s u),add_sub_cancel]

end Prescribe

end CyclicDelay
