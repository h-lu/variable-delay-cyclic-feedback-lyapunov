module

public import Delay.PastSpectrum
public import Delay.Plateau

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

def number (r : ℝ) := {a ∈ f.levels | r < a}.ncard

theorem earlier (ht : t ∈ f.levels) (hs : s < t) : f.number t < f.number s := by
  apply Set.ncard_lt_ncard _ (f.finite_levels.sep _)
  exact ⟨fun _ h => ⟨h.1,hs.trans h.2⟩,fun he => (lt_irrefl t) (he (show t ∈
    {a ∈ f.levels | s < a} from ⟨ht,hs⟩)).2⟩

variable {ν δ α : ℝ} {x y : Curve c} {ξ : Arguments c} {e : Signal c}
variable {ε d : ℝ}
namespace Policy
variable {f} (w : f.Policy ε)

def admits (ν s : ℝ) (φ : History c) (n : ℕ) :=
  ∃ r ∈ f.levels, f.Guard ν r w.H s φ ∧ f.number r = n

def index (ν : ℝ) : Index c := fun s φ =>
  if h : ∃ n, w.admits ν s φ n then (Nat.find h : ℕ∞) else ⊤

theorem spec (h : w.index ν s φ < ⊤) :
    ∃ r ∈ f.levels, f.Guard ν r w.H s φ ∧ w.index ν s φ = (f.number r : ℕ∞) := by
  unfold index at h ⊢
  split
  · next hh =>
      obtain ⟨r,hr,hg,he⟩ := Nat.find_spec hh
      exact ⟨r,hr,hg,by rw [he]⟩
  · simp_all

theorem le_number (hr : r ∈ f.levels) (hg : f.Guard ν r w.H s φ) :
    w.index ν s φ ≤ (f.number r : ℕ∞) := by
  have ha : w.admits ν s φ (f.number r) := ⟨r,hr,hg,rfl⟩
  have he : ∃ n, w.admits ν s φ n := ⟨_,ha⟩
  rw [index,dite_eq_left he]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' he ha)

theorem finite_values (ν : ℝ) :
    {n : ℕ | ∃ t φ, w.index ν t φ = (n:ℕ∞)}.Finite := by
  apply (f.finite_levels.image f.number).subset
  rintro n ⟨s,φ,h⟩
  obtain ⟨r,hr,_,he⟩ := w.spec (h.trans_lt (ENat.natCast_lt_top _))
  exact ⟨r,hr,ENat.natCast_inj.mp (he.symm.trans h)⟩

theorem closed (hn : ν ∈ Icc 0 w.δ) : ClosedSublevels (w.index ν) := by
  intro p
  have he : {z : ℝ × History c | w.index ν z.1 z.2 ≤ (p:ℕ∞)} =
      ⋃ r ∈ {r ∈ f.levels | f.number r ≤ p},
        {z : ℝ × History c | f.Guard ν r w.H z.1 z.2} := by
    ext z
    simp only [mem_iUnion,mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨r,hr,hg,hz⟩ := w.spec (h.trans_lt (ENat.natCast_lt_top _))
      exact ⟨r,⟨hr,ENat.natCast_le_natCast.mp (hz.symm.trans_le h)⟩,hg⟩
    rintro ⟨r,⟨hr,hp⟩,hg⟩
    exact (w.le_number hr hg).trans (ENat.natCast_le_natCast.mpr hp)
  rw [he]
  exact (f.finite_levels.sep _).isClosed_biUnion fun r hr =>
    Guard.closed f (w.unit hn) (level_pos hr.1) w.H

theorem mono (h : ∀ r ∈ f.levels, f.Guard ν r w.H s φ → f.Guard ν r w.H t ψ) :
    w.index ν t ψ ≤ w.index ν s φ := by
  rcases lt_or_eq_of_le (le_top : w.index ν s φ ≤ ⊤) with he|he
  · obtain ⟨r,hr,hg,hi⟩ := w.spec he
    exact (w.le_number hr (h r hr hg)).trans_eq hi.symm
  rw [he]
  exact le_top

theorem decrease (hn : ν ∈ Icc 0 w.δ) : Nonincrease (f.Run ν) (w.index ν) :=
  fun _ _ _ hx => w.mono fun _ _ hg => hg.flow (w.unit hn) hx

theorem hom (ν : ℝ) : Homogeneous (w.index ν) :=
  fun _ _ _ ha => le_antisymm (w.mono fun _ _ hg => hg.scale ha)
    (w.mono fun _ _ hg => (Guard.smul_iff ha).mp hg)

theorem sym (hn : ν ∈ Icc 0 w.δ) (hp : PeriodicData f.q f.η d) :
    Function.Periodic (w.index ν) d :=
  fun _ => funext fun _ => le_antisymm (w.mono fun _ _ hg => hg.translate (w.unit hn) hp)
    (w.mono fun _ _ hg => (f.guard_iff (w.unit hn) hp).mp hg)

theorem static_index (hn : ν ∈ Icc 0 w.δ) (hq : ConstantCoefficients f.q)
    (hd : ∀ j, Static (lag f.η j)) : Static (w.index ν) := by
  intro s t
  simpa only [add_sub_cancel] using w.sym hn (hq.periodic hd (s-t)) t

end Policy
end Floquet


end CyclicDelay
