module

public import Delay.Complexification
public import Delay.Orbit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {q : Coeff c} {η : Arguments c} {T : ℝ} {b : Bounds} {U : Operators c}

theorem lag_static_read (h : ∀ j, Static (lag η j)) (j : Row c) (t : ℝ) :
    η.read j t = t - lag η j 0 := by rw [← h j t 0, lag, sub_sub_cancel]

theorem static_clocks (h : ∀ j, Static (lag η j)) : Clocks η := by
  intro j
  rw [show η.read j = fun t => t - lag η j 0 from funext (lag_static_read h j)]
  exact ⟨continuous_id.sub continuous_const, fun a b hab => sub_lt_sub_right hab _⟩

theorem ConstantCoefficients.periodic (h : ConstantCoefficients q)
    (hd : ∀ j, Static (lag η j)) (T : ℝ) : PeriodicData q η T := by
  refine ⟨fun i => ⟨fun u => (h.1 i).1 _ u, fun u => (h.1 i).2 _ u⟩,
    fun j u => h.2 j _ u, fun j => ⟨?_, fun u => hd j _ u⟩⟩
  rw [show lag η j = fun _ => lag η j 0 from funext (fun t => hd j t _)]
  exact continuous_const

theorem PeriodicData.read_add (hp : PeriodicData q η T) (j : Row c) (t : ℝ) :
    η.read j (t+T) = η.read j t + T := by
  have hh := (hp.2.2 j).2 t
  unfold lag at hh
  linarith

theorem PeriodicData.observe (hp : PeriodicData q η T) (φ : History c) (i : Row c) (t : ℝ) :
    CyclicDelay.observe η (t+T) φ i = CyclicDelay.observe η t φ i := by
  have he : (⟨η.read (sender i) (t+T) - (t+T), η.band (sender i) (t+T)⟩ : Window c) =
      ⟨η.read (sender i) t - t, η.band (sender i) t⟩ := by
    apply Subtype.ext
    change η.read _ _ - _ = η.read _ _ - _
    rw [hp.read_add, add_sub_add_right_eq_sub]
  unfold CyclicDelay.observe
  rw [he]

theorem PeriodicData.law (hp : PeriodicData q η T) : Function.Periodic (rhs q η) T := by
  intro t
  funext φ i
  simp only [rhs, (hp.1 i).1 t, (hp.1 i).2 t, hp.observe φ i t, reverseTerm, fun j => hp.2.1 j t]

theorem PeriodicData.operator (hp : PeriodicData q η T) (hb : BoundedBy q b)
    (hU : Represents (Solves (rhs q η)) U) {s t : ℝ} (hst : s ≤ t) :
    U (t+T) (s+T) = U t s :=
  hU.periodic (hb.lawBounds hp.measurable) hp.law hst

theorem PeriodicData.monodromy (hp : PeriodicData q η T) (hb : BoundedBy q b)
    (hU : Represents (Solves (rhs q η)) U) (hT : 0 ≤ T)
    {M : ℝ → ComplexOperator c} (hM : ∀ s, Complexifies (U (s+T) s) (M s)) :
    Function.Periodic M T := by
  intro s
  have he := hM (s+T)
  rw [hp.operator hb hU (le_add_of_nonneg_right hT)] at he
  exact he.unique (hM s)

end CyclicDelay
