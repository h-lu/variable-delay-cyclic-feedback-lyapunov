module

public import Delay.InitialBlocks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}


theorem Static.value {f : ℝ → ℝ} {a b : ℝ} (h : Static f) (hb : InRange f a b) (t : ℝ) :
    f t ∈ Icc a b := by
  obtain ⟨u,hu⟩ := hb.2.exists
  rwa [h t u]

def Tiny (J : Set (Link c)) (q : Coeff c) (ε : ℝ) := ∀ j ∈ J, q.back j 0 ≤ ε

namespace ConstantCase
variable (h : ConstantCase b J q)
include h

theorem a (i : Row c) : q.a i 0 ∈ Icc (-b.M) b.M :=
  (h.1.1 i).1.value (h.2.1.1 i).1 _

theorem bval (i : Row c) : q.b i 0 ∈ Icc b.β b.M :=
  (h.1.1 i).2.value (h.2.1.1 i).2 _

theorem bpos (i : Row c) : 0 < q.b i 0 := b.hβ.trans_le (h.bval i).1

theorem back (j : Link c) : q.back j 0 ∈ Icc 0 b.M :=
  (h.1.2 j).value (h.2.1.2 j) _

theorem off {j : Link c} (hj : j ∉ J) : q.back j 0 = 0 := by
  obtain ⟨u,hu⟩ := (h.2.2 j hj).exists
  exact (h.1.2 j 0 u).trans hu

theorem small (he : 0 ≤ ε) (ht : Tiny J q ε) (j : Link c) : q.back j 0 ≤ ε := by
  by_cases hj : j ∈ J
  · exact ht _ hj
  rw [h.off hj]; exact he

end ConstantCase

theorem static_gap (hd : ∀ j, Static (lag η j)) (j : Row c) (t : ℝ) :
    lag η j 0 ≤ t - circuit η t := by
  let i := receiver j
  have he := partialClock_step η i t
  rw [show sender i = j from sender_receiver j,lag_static_read hd] at he
  have ht := partialClock_antitone η t (show i.val+1 ≤ c.m from i.isLt)
  change partialClock η c.m t ≤ partialClock η (i.val+1) t at ht
  rw [partialClock_circuit,he] at ht
  linarith [(aligned_band η t i).2]

theorem nonidentity (hp : ∃ j, 0 < lag η j 0) : ¬ IdentityClocks η := by
  obtain ⟨i,hi⟩ := hp
  intro h
  rw [lag,h,sub_self] at hi
  exact lt_irrefl _ hi

def constantData (η : Arguments c) (q : Coeff c) (ν : ℝ) : Data c := ⟨η,ν,q.back,fun _ => 0⟩

def constantPars (b : Bounds) (a rate : ℝ) (ha : 0 < a) (hr : 0 < rate) : Parameters :=
  ⟨b,a,ha,id,⟨rfl,monotone_id.monotoneOn _,tendsto_id.mono_left nhdsWithin_le_nhds⟩,rate,hr,0⟩

theorem constant_admissible (hd : ∀ j, Static (lag η j)) {i : Row c}
    (ha : 0 < lag η i 0) (hr : 0 < rate) {ν : ℝ} (hn : 0 < ν)
    (h : ConstantCase b J q) (ht : Tiny J q (ν/c.r)) :
    Admissible (constantPars b _ _ ha hr) ν (constantData η q ν) := by
  refine ⟨static_clocks hd,fun j => ⟨?_,?_⟩,Or.inr (static_gap hd i),hn,le_rfl,
    fun j => ⟨h.2.1.2 j,?_⟩,⟨aemeasurable_const,ae_of_all _ (fun _ => ⟨le_rfl,b.pos.le⟩)⟩,
    fun t => ?_⟩
  · change HasModulus id (η.read j)
    intro s t
    rw [lag_static_read hd,lag_static_read hd,sub_sub_sub_cancel_right]; exact le_rfl
  · change HasModulus id (inverseClock η j)
    intro s t
    have he (u : ℝ) : inverseClock η j u = u+lag η j 0 := by
      have hh := (static_clocks hd).right_inv j u
      rw [lag_static_read hd] at hh
      exact sub_eq_iff_eq_add.mp hh
    rw [he,he,add_sub_add_right_eq_sub]; exact le_rfl
  · intro t
    have he : q.back j = fun _ => q.back j 0 := funext (fun t => h.1.2 _ t _)
    change (∫ v in η.read j.val t..t, q.back j v) ≤ ν
    rw [he,intervalIntegral.integral_const,smul_eq_mul]
    calc
      _ ≤ c.r * (ν/c.r) := mul_le_mul (lag_range _ _ _).2
        (h.small (div_nonneg hn.le c.hr.le) ht j) (h.back j).1 c.hr.le
      _ = ν := mul_div_cancel₀ _ c.hr.ne'
  change (∫ _ in t-c.r..t, (0:ℝ)) ≤ ν
  simpa using hn.le


end CyclicDelay
