module

public import Delay.VisitBound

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

structure VisitsPlan where
  γ : ℝ
  D : ℝ
  N : ℕ
  pos : 0 < γ
  length : 0 < D
  bound : ∀ s φ, f.P 1 s φ = φ → ¬ f.Visits γ D s φ N

theorem plan (h : SpectralTest .ordinary f.η f.T f.M) : Nonempty f.VisitsPlan := by
  obtain ⟨a,ha,hh⟩ := f.group_margin h
  have he : f.Protects (a/2) := by
    unfold Protects
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] 
  obtain ⟨D,hD,N,hb⟩ := f.visit_bound (half_pos ha) he
  exact ⟨⟨_,_,_,half_pos ha,hD,hb⟩⟩

namespace VisitsPlan
variable {f} (p : VisitsPlan f) {n : ℕ}

def misses (s : ℝ) (φ : History c) (n : ℕ) :=
  f.P 1 s φ = φ ∧ ¬ f.Visits p.γ p.D s φ n

/-- The first missing length is one more than the maximal number of visits. -/
def index : Index c := fun s φ =>
  if h : ∃ k, p.misses s φ k then (Nat.find h : ℕ∞) else ⊤

theorem le (h : p.misses s φ n) : p.index s φ ≤ (n : ℕ∞) := by
  have he : ∃ k, p.misses s φ k := ⟨_,h⟩
  rw [index,dite_eq_left he]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' he h)

theorem finite_iff : p.index s φ < ⊤ ↔ f.P 1 s φ = φ := by
  constructor
  · unfold index
    split
    · next h => exact fun _ => (Nat.find_spec h).1
    · simp
  exact fun h => (p.le ⟨h,p.bound _ _ h⟩).trans_lt (ENat.natCast_lt_top _)

theorem spec (h : p.index s φ < ⊤) : ∃ n : ℕ, p.index s φ = (n:ℕ∞) ∧ p.misses s φ n := by
  unfold index at h ⊢
  split
  · next he => exact ⟨_,rfl,Nat.find_spec he⟩
  · simp_all

theorem finite_values : {n : ℕ | ∃ s φ, p.index s φ = (n:ℕ∞)}.Finite := by
  apply (finite_Iic p.N).subset
  rintro k ⟨s,φ,h⟩
  have hh := p.finite_iff.mp (h.trans_lt (ENat.natCast_lt_top _))
  exact ENat.natCast_le_natCast.mp (h.symm.trans_le (p.le ⟨hh,p.bound _ _ hh⟩))

theorem monotone (h : ∀ n, p.misses s φ n → p.misses t ψ n) :
    p.index t ψ ≤ p.index s φ := by
  rcases lt_or_eq_of_le (le_top : p.index s φ ≤ ⊤) with hf|hf
  · obtain ⟨n,he,hn⟩ := p.spec hf
    exact (p.le (h _ hn)).trans_eq he.symm
  rw [hf]; exact le_top

theorem closed : ClosedSublevels p.index := by
  intro k
  apply isClosed_of_closure_subset
  rintro ⟨s,φ⟩ hp
  obtain ⟨Z,hZ,hz⟩ := of_closure hp
  have he : ∀ᶠ i in along, ∃ n : Fin (k+1), p.misses (Z i).1 (Z i).2 n.val := by
    apply Eventually.of_forall
    intro i
    have hi : p.index (Z i).1 (Z i).2 ≤ (k:ℕ∞) := hZ i
    obtain ⟨n,hn,hh⟩ := p.spec (hi.trans_lt (ENat.natCast_lt_top _))
    exact ⟨⟨n,Nat.lt_succ_of_le (ENat.natCast_le_natCast.mp (hn.symm.trans_le hi))⟩,hh⟩
  obtain ⟨n,hn⟩ := along_exists.mp he
  have ht : p.misses s φ n.val := by
    refine ⟨tendsto_nhds_unique (f.jointP one_pos hz.fst_nhds hz.snd_nhds)
      (hz.snd_nhds.congr' (hn.mono fun _ hh => hh.1.symm)),fun hv => ?_⟩
    obtain ⟨i,h₁,h₂⟩ := (hn.and (hv.persist p.length hz)).exists
    exact h₁.2 h₂
  exact (p.le ht).trans (ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ n.isLt))

theorem scale {α : ℝ} (ha : α ≠ 0) : p.index s (α • φ) ≤ p.index s φ := by
  apply p.monotone
  rintro n ⟨he,hv⟩
  refine ⟨by rw [map_smul,he],fun h => hv ?_⟩
  simpa only [inv_smul_smul₀ ha] using h.scale (inv_ne_zero ha)

theorem hom : Homogeneous p.index := by
  intro s φ α ha
  apply le_antisymm (p.scale ha)
  simpa only [inv_smul_smul₀ ha] using p.scale (s := s) (φ := α • φ) (inv_ne_zero ha)

theorem shift {d : ℝ} (hp : PeriodicData f.q f.η d) :
    p.index (s+d) φ ≤ p.index s φ := by
  apply p.monotone
  rintro n ⟨he,hv⟩
  refine ⟨by rw [f.symP hp _ _,he],fun h => hv ?_⟩
  simpa only [add_neg_cancel_right] using h.shift hp.neg p.length

theorem sym {d : ℝ} (hp : PeriodicData f.q f.η d) : Function.Periodic p.index d := by
  intro s
  funext φ
  apply le_antisymm (p.shift hp)
  simpa only [add_neg_cancel_right] using p.shift (s := s+d) (φ := φ) hp.neg

end VisitsPlan
end Floquet


end CyclicDelay
