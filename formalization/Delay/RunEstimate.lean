module

public import Delay.RunModulus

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

def comparison (K B : ℝ) := Real.exp (2*f.K*B) * (f.modC K B + grow f.J B)

theorem comparison_pos (hk : 0 ≤ K) (B : ℝ) : 0 < f.comparison K B :=
  mul_pos (Real.exp_pos _) (add_pos (f.modC_pos hk _) (grow_pos _ _))

namespace Ctrl
variable {f} (g : Ctrl f ν)

theorem error (hn : ν ∈ Icc 0 1) (hν : ν ≤ δ) (ht : t-s ≤ B)
    (hK : 0 ≤ K) (hi : regularAt x s K δ R) (hx : Solves g.law x s t) (i : Row c) :
    ∀ᵐ u, u ∈ Icc s t →
      ‖g.law u (segment x u) i - rhs f.q f.η u (segment x u) i‖ ≤
        f.K*((f.modC K B+grow f.J B)*δ*R) := by
  have hs : f.Run ν x s t := ⟨g,hx⟩
  have hδ := hn.1.trans hν
  have hR := (norm_nonneg _).trans hi.1
  have hc := f.modC_pos hK B
  have hg := grow_pos f.J B
  have h₁ : f.b.M ≤ f.K := by unfold Floquet.K; linarith [f.b.pos]
  have h₂ := f.b.hM.trans h₁
  filter_upwards [(f.bounded.1 i).2.2,(g.norm i).2] with u hu hv
  intro he
  have hm : ‖(observe g.ξ u (segment x u) i).2-(observe f.η u (segment x u) i).2‖ ≤
      f.modC K B*δ*R := by
    let j := sender i
    have mem (η : Arguments c) : η.read j u ∈ Icc (s-c.r) t :=
      ⟨by linarith [(η.band j u).1,he.1],by linarith [(η.band j u).2,he.2]⟩
    have hl := hs.close_pair hn ht hK hi (mem g.ξ) (mem f.η) (((g.actual j).2 u).trans hν)
    simp only [segment_read]
    exact (norm_le_pi_norm (x (g.ξ.read j u)-x (f.η.read j u)) j).trans hl
  have heq : g.law u (segment x u) i - rhs f.q f.η u (segment x u) i =
      rowSign i*f.q.b i u*((observe g.ξ u (segment x u) i).2 -
      (observe f.η u (segment x u) i).2) + g.u i u*ν*‖segment x u‖ := by
    simp only [law,controlled,rhs]
    ring
  rw [heq,add_mul,add_mul,mul_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    apply mul_le_mul _ hm (norm_nonneg _) f.laws.pos.le
    rw [Real.norm_eq_abs,abs_mul,rowSign_abs,one_mul,abs_of_nonneg (f.b.hβ.le.trans hu.1)]
    exact hu.2.trans h₁
  · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hn.1,abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ (1*δ)*(grow f.J B*R) :=
        mul_le_mul (mul_le_mul (abs_le.mpr hv) hν hn.1 zero_le_one)
          (hs.bound hn ht hi.1 he) (norm_nonneg _) (by positivity)
      _ = grow f.J B*δ*R := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h₂

end Ctrl

theorem Run.compare {f : Floquet c} (hx : f.Run ν x s t) (hn : ν ∈ Icc 0 1) (hν : ν ≤ δ)
    (ht : t-s ≤ B) (hK : 0 ≤ K) (hi : regularAt x s K δ R) :
    ‖segment x t - f.U t s (segment x s)‖ ≤ f.comparison K B*δ*R := by
  obtain ⟨g,hg⟩ := hx
  obtain ⟨y,hy,hf,hu⟩ := f.rep.trajectory s (segment x s)
  have hδ := hn.1.trans hν
  have hR := (norm_nonneg _).trans hi.1
  have hc := f.modC_pos hK B
  have hp := grow_pos f.J B
  rw [hu _ hg.1,norm_sub_rev]
  apply (f.laws.residual (g.bounds hn) (hf _ hg.1) hg hy
    (d := (f.modC K B+CyclicDelay.grow f.J B)*δ*R) (by positivity)
    (g.error hn hν ht hK hi hg)).trans
  unfold growthWeight comparison
  rw [max_eq_right hg.1,← mul_assoc,← mul_assoc]
  have := f.laws.pos
  gcongr

theorem accuracy (hK : 0 ≤ K) (B : ℝ) (he : 0 < ε) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ν ∈ Icc 0 δ, ∀ x s t R, f.Run ν x s t → t-s ≤ B →
      regularAt x s K δ R → ‖segment x t - f.U t s (segment x s)‖ ≤ ε*R := by
  let C := f.comparison K B
  have hC : 0 < C := f.comparison_pos hK _
  let δ := min 1 (ε/C)
  have hp : 0 < δ := lt_min one_pos (div_pos he hC)
  have h1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ,⟨hp,h1⟩,fun ν hn x s t R hx ht hi =>
    (hx.compare ⟨hn.1,hn.2.trans h1⟩ hn.2 ht hK hi).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).mp (min_le_right _ _))
    ((norm_nonneg _).trans hi.1)

end Floquet


end CyclicDelay
