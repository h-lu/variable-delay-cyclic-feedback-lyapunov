module

public import Delay.FarTransfer

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Auto

def Rapid (x : Curve c) := ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
  ∀ t ≥ (0:ℝ), ‖x t‖ ≤ C * Real.exp (-a*t)

def ZeroFrom (q : Coeff c) (η : Arguments c) :=
  ∀ x, Forward (Solves (rhs q η)) x 0 → Rapid x → x 0 = 0

end Auto

namespace Floquet
open Auto Sp Module End
open scoped ComplexConjugate
variable {f : Floquet c} {s t r : ℝ} {x y : ComplexHistory c} {z w : ℂ}

variable {φ : History c} {a : ℝ}

def jointZero (f : Floquet c) (φ : History c) := ∀ r, 0 < r → f.cutAt r φ = 0

theorem rapid_history (h : f.jointZero φ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ (0:ℝ), ‖f.evalTime t φ‖ ≤ C * Real.exp (-a*t) := by
  obtain ⟨b,hb,K,hK,hk⟩ := f.upper (Real.exp_pos (-a*f.T))
  have hp := one_pos.trans_le hK
  have hw := f.Wpos f.T
  refine ⟨f.W f.T * (K * (‖φ‖+1)) * Real.exp (a*f.T),by positivity,fun t ht => ?_⟩
  obtain ⟨n,h₁,h₂⟩ := f.divide_period ht
  have hu := hk n 0 φ (h _ (Real.exp_pos _))
  rw [f.iterate] at hu
  have hs : 0 ≤ 0+n*f.T := by simpa using f.stage_pos n
  have hb' : b^n ≤ Real.exp (-a*(0+n*f.T)) := by
    have hm := pow_le_pow_left₀ hb.1.le hb.2.le n
    rw [← exp_steps,sub_zero] at hm
    exact hm
  have he := Real.exp_le_exp.mpr
    (show -a*(0+n*f.T) ≤ a*f.T + -a*t by nlinarith)
  rw [Real.exp_add] at he
  calc
    _ = ‖f.U t (0+n*f.T) (f.U (0+n*f.T) 0 φ)‖ := by rw [f.rep.compose hs h₁]
    _ ≤ f.W f.T * (K*b^n*‖φ‖) :=
      (f.bound h₁ h₂ _).trans (mul_le_mul_of_nonneg_left hu hw.le)
    _ ≤ f.W f.T * (K*(Real.exp (a*f.T) * Real.exp (-a*t))*(‖φ‖+1)) := by
      have := hb.1
      gcongr
      · exact hb'.trans he
      · exact le_add_of_nonneg_right one_pos.le
    _ = _ := by ring

theorem rapid_curve {X : Curve c} (hx : Forward (Solves (rhs f.q f.η)) X 0)
    (h : f.jointZero (segment X 0)) : Rapid X := by
  intro a ha
  obtain ⟨C,hc,hh⟩ := rapid_history h ha
  refine ⟨C,hc,fun t ht => (norm_now_le X t).trans ?_⟩
  rw [← f.rep.2 _ _ _ (hx _ ht)]
  exact hh _ ht

namespace Stationary
variable (h : f.Stationary) (hz : ZeroFrom f.q f.η)
include h hz

omit h in
theorem initial_zero (hp : f.jointZero φ) : φ (origin c) = 0 := by
  obtain ⟨X,hx,he,_⟩ := f.rep.trajectory 0 φ
  rw [← hx] at hp ⊢
  rw [segment_at]
  exact hz _ he (rapid_curve he hp)

theorem vanishing (hp : f.jointZero φ) (ht : 0 ≤ t) : f.evalTime t φ (origin c) = 0 :=
  initial_zero hz fun r hr => by rw [h.proj hr ht,hp r hr,map_zero]

theorem extinct (ht : c.r ≤ f.T) : f.Extinct := by
  intro φ hp
  obtain ⟨X,hx,_,hh⟩ := f.rep.trajectory 0 φ
  rw [evalTime,hh _ f.Tpos.le]
  apply ContinuousMap.ext
  intro θ
  have ha : 0 ≤ f.T + θ.val := by linarith [θ.property.1]
  have he := h.vanishing hz hp ha
  rw [evalTime,hh _ ha,segment_at] at he
  exact he

end Stationary
end Floquet

end CyclicDelay
