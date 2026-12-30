module

public import Delay.SemiSimple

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


def modePlane (z : ℂ) (u : Row c → ℂ) :=
  Submodule.span ℂ {profile z u,profile (conj z) (fun i => conj (u i))}

theorem size_modePlane (z : ℂ) (u : Row c → ℂ) : finrank ℂ (modePlane z u) ≤ 2 := by
  unfold modePlane
  apply (finrank_span_le_card _).trans
  rw [Set.toFinset_insert,Set.toFinset_singleton]
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem profile_scale (z a : ℂ) (u : Row c → ℂ) :
    profile z (a • u) = a • profile z u := by
  ext θ i
  simp only [profile,wave,ContinuousMap.coe_mk,ContinuousMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem profile_member (hq : ConstantCase b J q) (hu : u (first c) = 1)
    (hz : Kernel q η z u) (hw : Kernel q η w v) (he : w = z ∨ w = conj z) :
    profile w v ∈ modePlane z u := by
  rcases he with he|he
  · subst w
    rw [hz.prop hw hq hu,profile_scale]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  subst w
  rw [hz.reflect.prop hw hq (by simp [hu]),profile_scale]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem pair_equations {a b r u : ℂ} (hr : r.im ≠ 0) (hu : u ≠ 0)
    (h₁ : a*u + b*conj u = 0) (h₂ : a*(r*u) + b*conj (r*u) = 0) : a = 0 ∧ b = 0 := by
  have hh : conj r ≠ r := fun he => hr (Complex.conj_eq_iff_im.mp he)
  rw [map_mul] at h₂
  have hb : b = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hh)
      (show conj u ≠ 0 by simpa using hu))
    linear_combination h₂ - r*h₁
  exact ⟨(mul_eq_zero.mp (by simpa [hb] using h₁ : a*u = 0)).resolve_right hu,hb⟩

theorem embed_zero_at {φ : History c} {θ : Window c} (h : φ θ i = 0) :
    embed c φ θ i = 0 := by
  change (assemble _ _ _ _) = _
  simp [assemble,h]

theorem Visible.plane (hh : Visible q η z u) {φ : History c} (hv : embed c φ ∈ modePlane z u)
    (hn : φ ≠ 0) : ¬ Adjacent η 0 φ := by
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hv
  rintro ⟨i,hi⟩
  obtain ⟨hu,r,hr,hg⟩ := hh i
  have h₁ : φ (origin c) i = 0 := congrArg Prod.fst hi
  have h₂ : φ (lagPoint η (sender i)) (sender i) = 0 := by
    have he' := congrArg Prod.snd hi
    simpa [observe,lagPoint,delay,lag] using he'
  have e₁ := congrArg (fun X : ComplexHistory c => X (origin c) i) he
  have e₂ := congrArg (fun X : ComplexHistory c => X (lagPoint η (sender i)) (sender i)) he
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,profile_origin,embed_zero_at h₁] at e₁
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,embed_zero_at h₂] at e₂
  simp only [lagPoint,profile,ContinuousMap.coe_mk,wave,Complex.ofReal_neg,
    mul_neg] at e₂
  have hh' : a*(r*u i) + b*conj (r*u i) = 0 := by
    rw [← hg]
    simp only [map_mul,map_neg,Complex.conj_ofReal,← Complex.exp_conj,neg_mul]
    linear_combination (forward q i:ℂ)*e₂
  obtain ⟨rfl,rfl⟩ := pair_equations hr hu e₁ hh'
  apply hn
  apply embed_inj c
  rw [← he,map_zero]
  ext θ j; simp

end Auto

end CyclicDelay
