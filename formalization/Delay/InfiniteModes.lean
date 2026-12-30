module

public import Delay.Rapid

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet
open Auto Sp Module End
open scoped ComplexConjugate
variable {f : Floquet c} {s t r : ℝ} {x y : ComplexHistory c} {z w : ℂ}

variable {φ : History c} {b : Bounds} {J : Set (Link c)}

theorem finite_threshold (hf : {z | Multiplier f.baseM z}.Finite) :
    ∃ r, 0 < r ∧ ∀ φ, f.cutAt r φ = 0 → f.jointZero φ := by
  have hl : ∃ r : ℝ, 0 < r ∧ ∀ μ, Multiplier f.baseM μ → r ≤ ‖μ‖ := by
    by_cases he : {z | Multiplier f.baseM z}.Nonempty
    · obtain ⟨μ,hμ,hm⟩ := hf.isCompact.exists_isMinOn he continuous_norm.continuousOn
      exact ⟨‖μ‖,norm_pos_iff.mpr hμ.1,fun _ hz => hm hz⟩
    exact ⟨1,one_pos,fun _ hz => (he ⟨_,hz⟩).elim⟩
  obtain ⟨r,hr,hh⟩ := hl
  refine ⟨r,hr,fun φ hp s hs => ?_⟩
  have h₁ := f.slice hr 0
  have h₂ := f.slice hs 0
  have h : proj f.baseM r (proj f.baseM s φ) = proj f.baseM s φ := by
    apply h₂.induct (h₂.idem φ) (p := fun x => proj f.baseM r x = x) (map_zero _)
    · intro x y hx hy;rw [map_add,hx,hy]
    rintro ρ hρ ⟨μ,hμ,rfl⟩ x hx
    exact h₁.modulus_high (hh μ ⟨norm_pos_iff.mp (hs.trans_le hρ),hμ⟩) hx
  rw [h₁.map h₁ (L := proj f.baseM s) h₂.commute,
    show proj f.baseM r φ = 0 from hp,map_zero] at h
  exact h.symm

namespace Stationary
variable (h : f.Stationary) (hz : ZeroFrom f.q f.η) (hq : ConstantCase b J f.q)
include h hz hq

theorem zero_storage (hp : f.jointZero φ) (i : Row c) (θ : Window c)
    (ht : f.η.read i 0 ≤ 0+θ.val) : φ θ i = 0 := by
  obtain ⟨X,hx,hf,he⟩ := f.rep.trajectory 0 φ
  have hh (u : ℝ) (hu : 0 ≤ u) : X u = 0 := by
    have hl := h.vanishing hz hp hu
    rwa [evalTime,he _ hu,segment_at] at hl
  let t := θ.val + delay f.η i
  have h₀ : 0 ≤ t := by unfold t delay lag;linarith
  let j := receiver i
  have ha := forward_rate h.coeff h.delays hf h₀ j
  have hb : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) (force f.q f.η X t j) (Ici t) t :=
    (ha.mono (Ici_subset_Ici.mpr h₀)).congr (fun _ hu => by rw [hh _ (h₀.trans hu)];rfl)
      (by rw [hh t h₀];rfl)
  have hc := hb.derivWithin (uniqueDiffWithinAt_Ici t)
  rw [show derivWithin (fun _ : ℝ => (0:ℝ)) (Ici t) t = 0 from
    (hasDerivWithinAt_const _ _ _).derivWithin (uniqueDiffWithinAt_Ici _),force,hh _ h₀,show sender j = i from sender_receiver i,
    show t - delay f.η i = θ.val from add_sub_cancel_right _ _] at hc
  simp only [Pi.zero_apply,mul_zero,zero_add] at hc
  rw [← hx]
  change X (0+θ.val) i = 0
  rw [zero_add]
  exact (mul_eq_zero.mp hc.symm).resolve_left (forward_ne hq _)

theorem infinite_modes (hpos : ∃ j, 0 < lag f.η j 0) :
    {z | Multiplier f.baseM z}.Infinite := by
  intro hf
  obtain ⟨r,hr,hz'⟩ := finite_threshold hf
  obtain ⟨i,hi⟩ := hpos
  let N := finrank ℝ (f.cutAt r).range + 1
  let A := Tent.axes hi (Nat.succ_pos (N-1)) le_rfl
  have hn : N ≤ N-1+1 := by omega
  let L := (f.cutAt r).rangeRestrict.toLinearMap.comp (A.sum N)
  have hi' : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hφ := hz' (A.sum N a) (congrArg Subtype.val ha)
    funext k
    obtain ⟨j,θ,hj,hθ⟩ := A.peak_value hn k
    exact (hθ a).symm.trans (h.zero_storage hz hq hφ j θ hj)
  have : FiniteDimensional ℝ (f.cutAt r).toLinearMap.range := (f.slice hr 0).finite
  have hle := LinearMap.finrank_le_finrank_of_injective hi'
  rw [finrank_pi,Fintype.card_fin] at hle
  exact Nat.not_succ_le_self _ hle

end Stationary
end Floquet

end CyclicDelay
