module

public import Delay.VisibleRatios

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {S : ℕ → ℝ} {U V X Y : ℕ → ℂ} {u v : ℂ}

/-- A first-order displacement tangent to the limit circle. For zero limit,
the scaled displacement must tend to zero. -/
structure Tangential (S : ℕ → ℝ) (U V : ℕ → ℂ) (u : ℂ) : Prop where
  left : Tendsto U along (𝓝 u)
  right : Tendsto V along (𝓝 u)
  speed : ∃ a : ℝ, Tendsto (fun n => (S n:ℂ)*(U n-V n)) along (𝓝 (a*Complex.I*u))

namespace Tangential

theorem self (S : ℕ → ℝ) (h : Tendsto U along (𝓝 u)) : Tangential S U U u :=
  ⟨h,h,0,by simp only [sub_self,mul_zero,Complex.ofReal_zero,zero_mul];exact tendsto_const_nhds⟩

theorem congr (h : Tangential S U V u) (hu : U =ᶠ[along] X) (hv : V =ᶠ[along] Y) :
    Tangential S X Y u := by
  obtain ⟨a,ha⟩ := h.speed
  exact ⟨h.left.congr' hu,h.right.congr' hv,a,ha.congr' (by
    filter_upwards [hu,hv] with n h₁ h₂;rw [h₁,h₂])⟩

theorem mul (h : Tangential S U V u) (k : Tangential S X Y v) :
    Tangential S (fun n => U n*X n) (fun n => V n*Y n) (u*v) := by
  obtain ⟨a,ha⟩ := h.speed
  obtain ⟨b,hb⟩ := k.speed
  refine ⟨h.left.mul k.left,h.right.mul k.right,a+b,?_⟩
  have he := (ha.mul k.left).add (h.right.mul hb)
  rw [show (a:ℂ)*Complex.I*u*v + u*((b:ℂ)*Complex.I*v) = ↑(a+b)*Complex.I*(u*v) by
    rw [Complex.ofReal_add]; ring] at he
  exact he.congr fun n => by ring

theorem sub_zero (h : Tangential S U V u) (k : Tangential S X Y 0) :
    Tangential S (fun n => U n-X n) (fun n => V n-Y n) u := by
  obtain ⟨a,ha⟩ := h.speed
  obtain ⟨_,hb⟩ := k.speed
  have hl := h.left.sub k.left
  have hr := h.right.sub k.right
  rw [mul_zero] at hb
  rw [_root_.sub_zero] at hl hr
  refine ⟨hl,hr,a,?_⟩
  have ht := ha.sub hb
  rw [_root_.sub_zero] at ht
  apply ht.congr
  intro n;ring

theorem shift (h : Tangential S U (fun n => V n - X n) u) (hx : Tendsto X along (𝓝 0)) :
    Tangential S (fun n => U n+X n) V u := by
  obtain ⟨a,ha⟩ := h.speed
  have h₁ := h.left.add hx
  have h₂ := h.right.add hx
  rw [add_zero] at h₁
  simp only [add_zero,sub_add_cancel] at h₂
  exact ⟨h₁,h₂,a,ha.congr (fun n => by ring)⟩

theorem norm_sq (h : Tangential S U V u) :
    Tendsto (fun n => S n * (‖U n‖^2 - ‖V n‖^2)) along (𝓝 0) := by
  obtain ⟨a,ha⟩ := h.speed
  have ht := to_real (ha.mul (to_conj (h.left.add h.right)))
  have hz : ((a:ℂ)*Complex.I*u * conj (u+u)).re = 0 := by simp;ring
  rw [hz] at ht
  apply ht.congr
  intro n
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem modulus (h : Tangential S U V u) (hn : u ≠ 0) :
    Tendsto (fun n => S n * (‖U n‖ - ‖V n‖)) along (𝓝 0) := by
  have hp := norm_pos_iff.mpr hn
  have ht := h.norm_sq.div (h.left.norm.add h.right.norm) (add_pos hp hp).ne'
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [h.left.norm.eventually_const_lt hp] with n hn
  rw [Pi.div_apply,div_eq_iff (add_pos_of_pos_of_nonneg hn (norm_nonneg _)).ne']
  ring

end Tangential
end Auto

end CyclicDelay
