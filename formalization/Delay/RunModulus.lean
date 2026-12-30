module

public import Delay.FutureGuard

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {ν δ α : ℝ} {x y : Curve c} {ξ : Arguments c} {e : Signal c}
variable {H B K D ε L : ℝ}

def regularAt (x : Curve c) (s K δ R : ℝ) : Prop :=
  ‖segment x s‖ ≤ R ∧ ∀ θ ψ : Window c,
    ‖segment x s θ - segment x s ψ‖ ≤ (K*|θ.val-ψ.val|+δ)*R

theorem regularAt.of_relaxed (h : Relaxed (segment x s) K δ) :
    regularAt x s K δ ‖segment x s‖ := ⟨le_rfl,h⟩

theorem past_pair (hi : regularAt x s K δ R) (hu : a ∈ Icc (s-c.r) s)
    (hv : b ∈ Icc (s-c.r) s) : ‖x a - x b‖ ≤ (K*|a-b|+δ)*R := by
  let u : Window c := ⟨a-s,by constructor <;> linarith [hu.1,hu.2]⟩
  let v : Window c := ⟨b-s,by constructor <;> linarith [hv.1,hv.2]⟩
  have h := hi.2 u v
  change ‖x (s+(a-s))-x (s+(b-s))‖ ≤ (K*|a-s-(b-s)|+δ)*R at h
  rwa [add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right] at h

def modC (K B : ℝ) := K + 1 + f.J*grow f.J B

theorem modC_pos (hK : 0 ≤ K) (B : ℝ) : 0 < f.modC K B :=
  add_pos (by positivity) (mul_pos f.Jpos (grow_pos _ _))

namespace Run
variable {f}

theorem bound (hx : f.Run ν x s t) (hn : ν ∈ Icc 0 1) (ht : t-s ≤ B)
    (hi : ‖segment x s‖ ≤ R) (hu : a ∈ Icc s t) : ‖segment x a‖ ≤ CyclicDelay.grow f.J B * R :=
  ((hx.restrict le_rfl hu.1 hu.2).grow hn ((sub_le_sub hu.2 le_rfl).trans ht)).trans
    (mul_le_mul_of_nonneg_left hi (grow_pos _ _).le)

theorem close_pair (hx : f.Run ν x s t) (hn : ν ∈ Icc 0 1) (ht : t-s ≤ B)
    (hK : 0 ≤ K) (hi : regularAt x s K δ R)
    (hu : a ∈ Icc (s-c.r) t) (hv : b ∈ Icc (s-c.r) t) (hd : |a-b| ≤ δ) :
    ‖x a - x b‖ ≤ f.modC K B * δ * R := by
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev]
    rw [abs_sub_comm] at hd
    exact this hv hu hd (le_of_not_ge hab)
  have hδ := (abs_nonneg _).trans hd
  have hR := (norm_nonneg _).trans hi.1
  have h₁ : ‖x a - x (min b s)‖ ≤ (K+1)*δ*R ∧ a ≤ s ∨ s ≤ a := by
    rcases le_total s a with h|h
    · exact .inr h
    left
    refine ⟨?_,h⟩
    have hm := le_min hab h
    have hh := past_pair hi ⟨hu.1,h⟩ ⟨hu.1.trans hm,min_le_right b s⟩
    have hl : |a-min b s| ≤ δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hm)]
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hd
      linarith [min_le_left b s]
    apply hh.trans
    rw [add_mul K 1,one_mul]
    gcongr
  let G := CyclicDelay.grow f.J B
  have hG : 0 < G := grow_pos _ _
  have hJ := f.Jpos
  have hb' := hv.2
  have hh (u : ℝ) (hu : s ≤ u) (hv : u ≤ b) (hw : a ≤ u) :
      ‖x u-x b‖ ≤ f.J*G*δ*R := by
    apply ((hx.choose.bounds hn).increment hx.choose_spec
      (fun _ hu => hx.bound hn ht hi.1 hu) ⟨hu,hv.trans hb'⟩
      ⟨hu.trans hv,hb'⟩).trans
    have hd' : |u-b| ≤ δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hv)]
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hd
      linarith
    calc
      _ ≤ f.J*(G*R)*δ := mul_le_mul_of_nonneg_left hd' (by positivity)
      _ = _ := by ring
  unfold modC
  rw [add_mul,add_mul]
  rcases h₁ with ⟨h,has⟩|h
  · rcases le_total b s with hbs|hsb
    · rw [min_eq_left hbs] at h
      exact h.trans (le_add_of_nonneg_right (by have := grow_pos f.J B; positivity))
    rw [min_eq_right hsb] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ (x s) _).trans
      (add_le_add h (hh s le_rfl hsb has))
  · exact (hh a h hab le_rfl).trans (le_add_of_nonneg_left (by positivity))

end Run

end Floquet


end CyclicDelay
