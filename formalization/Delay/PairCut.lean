module

public import Delay.PinGap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

/-- Align the two proposed zero entries. Rows later than the first entry all
use the read time of the second, so only two different upper times are needed. -/
def pairCut (η : Arguments c) (i : Row c) (s : ℝ) : Cut c :=
  fun k => if k ≤ i then s else η.read (sender i) s

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {i : Row c} {a z s u σ τ : ℝ} {T : Set (Sample c)}

theorem pairCut_self (η : Arguments c) (i : Row c) (s : ℝ) : pairCut η i s i = s := by
  simp [pairCut]

theorem pairCut_lt (η : Arguments c) (i : Row c) (s : ℝ) (k : Row c) :
    η.read (sender i) s ≤ pairCut η i s k ∧ pairCut η i s k ≤ s := by
  have hle := sub_nonpos.mp (η.band (sender i) s).2
  unfold pairCut
  split <;> constructor <;> first | exact hle | exact le_rfl

theorem pairCut_cont (hη : Clocks η) (i k : Row c) :
    Continuous (fun s => pairCut η i s k) := by
  by_cases h : k ≤ i
  · simp only [pairCut,ite_eq_left h]; exact continuous_id
  · simp only [pairCut,ite_eq_right h]; exact (hη _).1

theorem pairCut_mono (hη : Clocks η) (i : Row c) (h : u ≤ s) :
    pairCut η i u ≤ pairCut η i s := by
  intro k
  unfold pairCut
  split
  · exact h
  · exact (hη _).2.monotone h

theorem pairCut_valid (η : Arguments c) (i : Row c) (s : ℝ) : FeasibleCut η (pairCut η i s) := by
  constructor
  · intro k l h
    by_cases hk : k ≤ i
    · rw [show pairCut η i s k = s from ite_eq_left hk]
      exact (pairCut_lt _ _ _ _).2
    · rw [show pairCut η i s k = η.read (sender i) s from ite_eq_right hk]
      simp [pairCut,show ¬l ≤ i from fun he => hk (h.trans he)]
  · intro k
    by_cases hk : k ≤ i
    · have he : pairCut η i s k = s := ite_eq_left hk
      rw [he,lowerTime]
      exact (sub_nonpos.mp (η.band _ _).2).trans (pairCut_lt _ _ _ _).2
    · have hi : i.val < k.val := lt_of_not_ge hk
      have hne : k.val ≠ 0 := by omega
      rw [lowerTime,receiver,ite_eq_right hne]
      by_cases he : previous k ≤ i
      · have heq : k = sender i := by
          have hp : k.val-1 ≤ i.val := he
          have ht : i.val+1 < c.m := by omega
          apply Fin.ext
          rw [sender,dite_eq_left ht]
          simp only
          omega
        simp only [pairCut,ite_eq_left he,ite_eq_right hk]
        rw [heq]
      · simp only [pairCut,ite_eq_right hk,ite_eq_right he]
        exact sub_nonpos.mp (η.band _ _).2


theorem pairCut_sender (η : Arguments c) {i : Row c} (hi : i ≠ lastRow c) (s : ℝ) :
    pairCut η i s (sender i) = η.read (sender i) s := by
  apply ite_eq_right
  rw [Fin.le_def,(successor_nonlast _ hi).1]
  omega

variable {d : Cut c}

/-- Right of the two vanished entries one needs one sample of a prescribed sign
before any old sample. It may itself coincide with an old endpoint. -/
def RightWitness (η : Arguments c) (d : Cut c) (x : Curve c) (i : Row c) (σ : ℝ)
    (T : Set (Sample c)) : Prop :=
  ∃ D : Mark c, D.point ∈ available η d x ∧ (toRight η d x i).loc ≤ D.loc ∧
    σ*D.val < 0 ∧ Clear T (toRight η d x i) D

theorem order_of_witness (hη : Clocks η) (hσ : |σ| = 1) (hτ : τ = σ*rowSign i)
    (hcut : FeasibleCut η d) (h : Locked η d x T)
    (hy : Vacant T (current d x i)) (hz : Vacant T (toRight η d x i))
    (hr : RightWitness η d x i σ T) : OrderedPair η x i σ τ (d i) := by
  obtain ⟨D,hd,hle,hneg,hclear⟩ := hr
  have ha := current_available hcut x i
  have hb := right_available hcut x i
  have hlt := (current_lt_right η d x i).le
  have hg := ((clear_next _ _ _ _).mono h.valid).join hclear hz
  constructor
  · intro hp
    by_contra! hny
    apply h.impossible ha hb hd hlt hle hσ _ _ hneg hg
    · rwa [current_val]
    · rwa [right_val,← mul_assoc,← hτ]
  · intro hp hi hl
    by_contra! hnp
    let A := toLeft d x i
    have hA : A.point ∈ available η d x := current_available hcut _ _
    have hAy := (left_lt_current hi d x).le
    have hAg := ((clear_preceding hcut hη hi hl x).mono h.valid).join hg hy
    have hAn : σ*A.val < 0 := by
      unfold A
      rwa [left_val,(hcut.singleton hη hi hl).1]
    rcases hp with hy'|hz'
    · exact h.impossible hA ha hd hAy (hlt.trans hle) hσ hAn (by rwa [current_val]) hneg hAg
    · exact h.impossible hA hb hd (hAy.trans hlt) hle hσ hAn
        (by rwa [right_val,← mul_assoc,← hτ]) hneg hAg

/-- Parameterize the cuts by the physical time at row i. This also permits
using all the aligned times, with a nondegenerate first interval. -/
structure PathAt (η : Arguments c) (F : ℝ → Cut c) (i : Row c) (s a z : ℝ) : Prop where
  valid : ∀ u, FeasibleCut η (F u)
  time : ∀ u, F u i = u
  cont : ∀ k, Continuous (fun u => F u k)
  mono : Monotone F
  start : ∀ k, a < F s k
  stop : ∀ k, F s k ≤ z

theorem pairPath (hη : Clocks η) (ha : a < η.read (sender i) s) (hs : s ≤ z) :
    PathAt η (pairCut η i) i s a z :=
  ⟨pairCut_valid _ _,pairCut_self _ _,pairCut_cont hη _,fun _ _ => pairCut_mono hη _,
    fun k => ha.trans_le (pairCut_lt _ _ _ k).1,fun k => (pairCut_lt _ _ _ k).2.trans hs⟩

theorem Flat.right_witness_excludes (h : Flat η q b x a z)
    {F : ℝ → Cut c} (hp : PathAt η F i s a z)
    (ha : a < η.read (sender i) s)
    (h₁ : x s i = 0) (h₂ : x (η.read (sender i) s) (sender i) = 0)
    (hσ : |σ| = 1) (hτ : τ = σ*rowSign i)
    (ht : ∀ᶠ r in 𝓝[<] (η.read (sender i) s), τ*drive η x (sender i) r ≤ 0)
    (hf : ∃ᶠ r in 𝓝[<] (η.read (sender i) s), τ*drive η x (sender i) r < 0)
    (hw : ∀ T : Set (Sample c), T.Finite → T ⊆ untrimmed η (F s) x →
      ∀ᶠ u in 𝓝[<] s, RightWitness η (F u) x i σ (project η (F u) x '' T)) :
    False := by
  have hl (k : Row c) : Tendsto (fun v => F v k) (𝓝[<] s) (𝓝 (F s k)) :=
    (hp.cont k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hread := h.clocks.left_limit (sender i) s
  have hc : ∀ᶠ u in 𝓝[<] s, FeasibleCut η (F u) ∧
      (∀ k, a ≤ F u k) ∧ (∀ k, F u k ≤ z) := by
    have hl' (k) : ∀ᶠ u in 𝓝[<] s, a < F u k := (hl k).eventually (lt_mem_nhds (hp.start k))
    filter_upwards [self_mem_nhdsWithin,eventually_all.mpr hl'] with u hu hv
    exact ⟨hp.valid u,fun k => (hv k).le,fun k => (hp.mono (le_of_lt hu) k).trans (hp.stop k)⟩
  obtain ⟨T,hT,hsub,hlock⟩ := h.lock_pins (hp.valid s) (fun k => (hp.start k).le) hp.stop hl hc
  have hly : Tendsto (fun u => (current (F u) x i).point.value) (𝓝[<] s) (𝓝 0) := by
    rw [← h₁]
    simp only [current,entry,hp.time]
    exact (continuous_coord x _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlz : Tendsto (fun u => (toRight η (F u) x i).point.value) (𝓝[<] s) (𝓝 0) := by
    rw [← h₂]
    simp only [toRight,entry,hp.time]
    exact (continuous_coord x _).continuousAt.tendsto.comp (hread.mono_right nhdsWithin_le_nhds)
  have hy := projected_vacant h.clocks hT hsub hl (P := fun u => current (F u) x i)
    (fun u => current_available (hp.valid u) _ _) hly
  have hz := projected_vacant h.clocks hT hsub hl (P := fun u => toRight η (F u) x i)
    (fun u => right_available (hp.valid u) _ _) hlz
  have hs : s ≤ z := by simpa only [hp.time] using hp.stop i
  apply h.toExactOn.pair_contradiction ha hs hσ hτ h₁ h₂ _ ht hf
  filter_upwards [hlock,hy,hz,hw _ hT hsub] with u hu hy' hz' hw'
  simpa only [hp.time] using order_of_witness h.clocks hσ hτ (hp.valid u) hu hy' hz' hw'

end Variation

end CyclicDelay
