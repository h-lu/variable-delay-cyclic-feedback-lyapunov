module

public import Delay.EntireLattice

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

abbrev histories (s : ℝ) (x : Curve c) (j : ℤ) := segment x (s+j*f.T)

structure Returns (k : VectorKind) (s ρ : ℝ) (φ : History c) (x : Curve c)
    (v : History c) (d : ℕ) (N : ℕ → ℕ) : Prop where
  entire : Entire (Solves (rhs f.q f.η)) x
  start : segment x s = φ
  rad : 1 ≤ ρ
  top : v ∈ modulusSpace .ordinary (f.M s) ρ
  nz : v ≠ 0
  late : Tendsto N along atTop
  future : approach ρ d (f.histories s x) (fun n => N n) v
  past : approach ρ d (f.histories s x) (fun n => -(N n:ℤ)) v
  ord : k = .ordinary → v = φ ∧ BackwardBounded x ∧
    ∀ j : ℤ, segment x (s+j*f.T) ∈ modulusSpace .ordinary (f.M (s+j*f.T)) ρ

theorem returns (hr : 1 ≤ ρ) (hφ : φ ∈ modulusSpace k (f.M s) ρ) (hn : φ ≠ 0) :
    ∃ x v d N, f.Returns k s ρ φ x v d N := by
  let := (finite_circle (f.power s) (one_pos.trans_le hr)).fintype
  obtain ⟨z,d,hz⟩ := height_exists hr (f.extM s) hφ hn
  obtain ⟨hv,N,hN,hp,hm⟩ := hz.limits (f.extM s)
  let H (j : ℤ) := realPart (around z d j)
  have hh (j : ℤ) : f.U (s+f.T) s (H j) = H (j+1) := by
    unfold H
    rw [← hz.next]
    exact ((f.extM s _).1).symm
  obtain ⟨x,hx,he⟩ := f.rep.lattice f.laws f.per.law f.Tpos H hh
  have hh' : f.histories s x = H := funext he
  refine ⟨x,realPart (crown z d),d,N,hx,?_,hr,hz.group,hv,hN,hh'.symm ▸ hp,hh'.symm ▸ hm,?_⟩
  · simpa [H,hz.backZero] using he 0
  intro ho
  refine ⟨hz.pure ho,lattice_past f.laws hx (s := s) f.Tpos
    (C := ∑ i, ‖z i‖) (fun n => ?_),fun j => ?_⟩
  · rw [he]
    exact hz.backward ho _
  rw [he,f.perM.int_mul j s]
  exact hz.ordinary_at ho _

end Floquet

end CyclicDelay
