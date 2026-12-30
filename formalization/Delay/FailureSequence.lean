module

public import Delay.ResonanceFailure

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}


def ArbitrarilyFar (b : Bounds) (J : Set (Link c)) (η : Arguments c) :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ (q : Coeff c) (z w : ℂ),
    ConstantCase b J q ∧ (∀ j ∈ J, q.back j 0 ∈ Ioc 0 ε) ∧
    z.re < B ∧ Resonance q η z w

theorem ArbitrarilyFar.sequence (h : ArbitrarilyFar b J η) (hd : ∀ j, Static (lag η j)) :
    ∃ (q : ℕ → Coeff c) (a : ℕ → ℝ),
      Tendsto a atTop atBot ∧
      (∀ j ∈ J, (∀ n, 0 < (q n).back j 0) ∧ Tendsto (fun n => (q n).back j 0) atTop (𝓝 0)) ∧
      ∀ n, ConstantCase b J (q n) ∧ MeanFailure η (q n) (a n) := by
  choose q z w hq hs hn hh using fun n : ℕ => h (1/(n+1:ℝ)) (by positivity) (-n)
  refine ⟨q,fun n => (z n).re,?_,fun j hj =>
    ⟨fun n => (hs n j hj).1,?_⟩,fun n => ⟨hq n,(hh n).failure (hq n) hd⟩⟩
  · refine tendsto_atBot.mpr fun B => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-B))]
      with n hB using (hn n).le.trans (neg_le.mp hB)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hs n j hj).1.le)
      (fun n => (hs n j hj).2)

end Auto

end CyclicDelay
