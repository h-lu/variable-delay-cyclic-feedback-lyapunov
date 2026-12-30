module

public import Delay.BandMargin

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
variable {δ ε B D : ℝ} {n j : ℕ} {x : Curve c}


variable {R : ℕ → ℝ}


def Extinct := ∀ φ, (∀ r, 0 < r → f.cutAt r φ = 0) → f.evalTime f.T φ = 0

theorem cover_cut (h : Radii f.baseM R) (hi : {z | Multiplier f.baseM z}.Infinite)
    (he : f.Extinct) (hn : f.evalTime f.T φ ≠ 0) : ∃ j, f.cutAt (R j) φ ≠ 0 := by
  by_contra! hz
  apply hn
  apply he
  intro r hr
  obtain ⟨z,hz',hl⟩ := hi.exists_notMem_finite (finite_above (f.power 0) hr)
  obtain ⟨j,hj⟩ := h.onto z hz'
  have hle : R j ≤ r := hj.trans_le (le_of_not_ge (fun h' => hl ⟨hz',h'⟩))
  have hc := f.slice (h.pos j) 0
  have hc' := f.slice hr 0
  have hh := hc'.nested hc hle (hc'.idem φ)
  rw [hc.map hc (L := proj (f.M 0) r) hc'.commute,show proj (f.M 0) (R j) φ = 0 from hz j,
    map_zero] at hh
  exact hh.symm

structure FullPlan where
  R : ℕ → ℝ
  δ : ℕ → ℝ
  wait : ℕ → ℕ
  Rpos : ∀ j, 0 < R j
  pos : ∀ j, 0 < δ j
  fixed : f.Stationary
  cover : ∀ φ, f.evalTime f.T φ ≠ 0 → ∃ j, f.cutAt (R j) φ ≠ 0
  good : ∀ j φ, φ ≠ 0 → f.Last R j (δ j) φ → Separated f.η f.η (δ j) 0 φ
  next : ∀ j φ, δ (j+1)*‖φ‖ ≤ ‖f.cutAt (R j) φ‖ →
    f.Tube (R j) (δ j) (f.stage (wait j) φ)

theorem full_plan (hs : f.Stationary) (hi : {z | Multiplier f.baseM z}.Infinite)
    (he : f.Extinct) (hd : f.Detects) : Nonempty f.FullPlan := by
  obtain ⟨R,hR⟩ := radii (f.power 0) hi
  choose δ hp hh using f.margin_band hR hd
  choose w hw using fun j => f.enter hs (hR.pos j) (inv_pos.mpr (hp (j+1))) (hp j)
  exact ⟨⟨R,δ,w,hR.pos,hp,hs,fun _ => f.cover_cut hR hi he,hh,fun j φ h => hw j φ
    ((le_inv_mul_iff₀ (hp _)).mpr h)⟩⟩

namespace FullPlan
variable {f} (p : f.FullPlan)

def offset : ℕ → ℕ
  | 0 => 0
  | i+1 => offset i + p.wait i + 1

theorem grows (j : ℕ) : j ≤ p.offset j := by
  induction j with
  | zero => omega
  | succ j ih => rw [offset]; omega

def qualifies (φ : History c) (k : ℕ) :=
  (k = 0 ∧ f.evalTime f.T φ = 0) ∨
  ∃ j n, k = p.offset j+n ∧ f.Tube (p.R j) (p.δ j) (f.stage n φ)

theorem finite (φ : History c) : ∃ k, p.qualifies φ k := by
  by_cases hz : f.evalTime f.T φ = 0
  · exact ⟨0,Or.inl ⟨rfl,hz⟩⟩
  obtain ⟨j,hj⟩ := p.cover φ hz
  have hn : φ ≠ 0 := by intro he; apply hz; rw [he,map_zero]
  obtain ⟨n,hn'⟩ := f.enter p.fixed (p.Rpos j)
    (div_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hj)) (p.pos j)
  exact ⟨_,Or.inr ⟨j,n,rfl,hn' _ (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hj)).symm.le⟩⟩

def score (φ : History c) := Nat.find (p.finite φ)

theorem spec (φ : History c) : p.qualifies φ (p.score φ) := Nat.find_spec _

theorem le {k : ℕ} (h : p.qualifies φ k) : p.score φ ≤ k := Nat.find_min' _ h

theorem stage_le (h : f.Tube (p.R j) (p.δ j) (f.stage n φ)) :
    p.score φ ≤ p.offset j + n := p.le (Or.inr ⟨_,_,rfl,h⟩)

theorem inside_le (h : f.Tube (p.R j) (p.δ j) φ) :
    p.score φ ≤ p.offset j := by
  simpa only [Nat.add_zero] using p.stage_le (n := 0) (φ := φ)
    (by rw [f.stage_zero]; exact h)

end FullPlan
end Floquet

end CyclicDelay
