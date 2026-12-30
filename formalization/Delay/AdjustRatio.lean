module

public import Delay.EqualReal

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
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

namespace Design
variable {a : Design c}

theorem equations_reg (h : GoodPair (c.m-2) a.d a.C K z w) (hK : K ≠ 0) :
    Regular (a.equations (z.im = 0)) (w,K,0) (z.im/w.im,0) := by
  intro u v hu hv hf
  have h₁ := derivative_left hv
  have h₂ := derivative_left (derivative_right hv)
  have h₃ := derivative_right (derivative_right hv)
  have h₄ := derivative_left hf
  have h₅ := derivative_right hf
  let r := z.im/w.im
  have ha (he : z.im = 0) : v.2.2 = 0 := by
    have hh := derivative_im h₄
    simp only [equations,he,zero_div,ite_true,diagonal_real,Prod.fst_zero,Complex.zero_im] at hh
    exact h₃.unique hh
  have h₆ : HasDerivAt (fun t => sparseDet (c.m-2) a.d a.C (u t).2.1 (u t).2.2
      (tuned r (u t).1)) 0 0 := by
    simp only [equations,sparse,Prod.fst_zero] at h₄
    by_cases he : z.im = 0
    · simp only [ite_eq_left he] at h₄
      have hh := h₄.fun_sub (h₃.ofReal_comp.mul_const Complex.I)
      simpa only [add_sub_cancel_right,ha he,Complex.ofReal_zero,
        zero_mul,sub_zero] using hh
    simpa only [ite_eq_right he,add_zero] using h₄
  have hz := h.left.deriv hK (by rw [hu]) (by rw [hu]) (by rw [hu];exact h.tuned_eq)
    h₂ h₃ (tuned_deriv h₁ r) h₆
  simp only [equations,sparse,Prod.snd_zero] at h₅
  have hw := h.right.deriv hK (by rw [hu]) (by rw [hu]) (by rw [hu]) h₂ h₃ h₁ h₅
  obtain ⟨hk,ht,hw'⟩ := h.injective ha hz hw
  exact Prod.ext hw' (Prod.ext ((div_eq_zero_iff.mp hk).resolve_right hK) ht)

theorem equations_zero (h : GoodPair (c.m-2) a.d a.C K z w) :
    a.equations (z.im = 0) ((w,K,0),(z.im/w.im,0)) = 0 := by
  simp [equations,h.tuned_eq,sparse,h.left.eq,h.right.eq]

theorem rational_near (x : ℝ) :
    ∃ r : ℕ → ℚ, Tendsto (fun n => (r n:ℝ)) along (𝓝 x) := by
  choose r hr using fun n => exists_rat_btwn (lt_add_of_pos_right x (small_pos n))
  refine ⟨r,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => x + small n) along (𝓝 x) by
      simpa using small_zero.const_add x) (fun n => (hr n).1.le) (fun n => (hr n).2.le)⟩

theorem adjusted (h : GoodPair (c.m-2) a.d a.C K z w) (hK : K ≠ 0) :
    ∃ (u : ℕ → PairVars) (r : ℕ → ℚ),
      Tendsto u along (𝓝 (w,K,0)) ∧ Tendsto (fun n => (r n:ℝ)) along (𝓝 (z.im/w.im)) ∧
      (z.im = 0 → ∀ n, r n = 0) ∧
      ∀ᶠ n in along, a.det (u n).2.1 (u n).2.2 (small n) (tuned (r n) (u n).1) = 0 ∧
        a.det (u n).2.1 (u n).2.2 (small n) (u n).1 = 0 := by
  obtain ⟨r,hr,hr₀⟩ : ∃ r : ℕ → ℚ,
      Tendsto (fun n => (r n:ℝ)) along (𝓝 (z.im/w.im)) ∧ (z.im = 0 → ∀ n, r n = 0) := by
    by_cases he : z.im = 0
    · exact ⟨fun _ => 0,by simp [he],fun _ _ => rfl⟩
    obtain ⟨r,hr⟩ := rational_near (z.im/w.im)
    exact ⟨r,hr,fun h => (he h).elim⟩
  obtain ⟨u,hu,hf⟩ := (equations_reg h hK).continue
    (by simp [PairVars,Module.finrank_prod,Complex.finrank_real_complex])
    (a.equations_smooth _).contDiffAt (equations_zero h) (hr.prodMk_nhds small_zero)
  refine ⟨u,r,hu,hr,hr₀,?_⟩
  filter_upwards [hf] with n hn
  simp only [equations,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at hn
  refine ⟨?_,hn.2⟩
  by_cases he : z.im = 0
  · have hh := hn.1
    rw [ite_eq_left he,hr₀ he n,Rat.cast_zero] at hh
    have ht := congrArg Complex.im hh
    rw [diagonal_real,Complex.zero_im] at ht
    simpa only [hr₀ he n,Rat.cast_zero,ht,Complex.ofReal_zero,zero_mul,add_zero] using hh
  simpa only [ite_eq_right he,add_zero] using hn.1

end Design
end Auto

end CyclicDelay
