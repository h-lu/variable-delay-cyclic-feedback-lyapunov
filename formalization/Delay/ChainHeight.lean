module

public import Delay.LaurentOrbit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp

open Asymptotic Module End
variable {M : ComplexOperator c} {A : History c →L[ℝ] History c} {ρ : ℝ}
  {φ : History c} {kind : VectorKind} [Fintype (circle M ρ)]
  {x : circle M ρ → ComplexHistory c} {d : ℕ}


structure Height (kind : VectorKind) (x : circle M ρ → ComplexHistory c) (φ : History c)
    (d : ℕ) : Prop where
  rad : 1 ≤ ρ
  root : ∀ i, x i ∈ rootSpace kind M i.val
  back : ∑ i, x i = embed c φ
  last : ∀ i, chain M i.val (x i) (d+1) = 0
  alive : ¬ ∀ i, chain M i.val (x i) d = 0
  ord : kind = .ordinary → d = 0

theorem height_exists (hr : 1 ≤ ρ) (ha : Complexifies A M)
    (hφ : φ ∈ modulusSpace kind M ρ) (hn : φ ≠ 0) :
    ∃ (x : circle M ρ → ComplexHistory c) (d : ℕ), Height kind x φ d := by
  obtain ⟨x,hx,hb⟩ := embed_sum ha hφ
  let P (d : ℕ) := ∀ i, chain M i.val (x i) d = 0
  have he : ∃ d, P d := by
    apply Eventually.exists (f := atTop)
    apply eventually_all.mpr
    intro i
    obtain ⟨n,hn⟩ := (mem_maxGenEigenspace _ _ _).mp (root_le _ _ _ (hx i))
    filter_upwards [eventually_ge_atTop n] with m hm
    apply chain_end _ hm
    rw [chain,hn,smul_zero]
  have hp : Nat.find he ≠ 0 := by
    intro h
    have hh := Nat.find_spec he
    rw [h] at hh
    apply hn
    apply embed_inj c
    rw [← hb,map_zero]
    exact Finset.sum_eq_zero fun i _ => (chain_zero _ _ _).symm.trans (hh i)
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hp
  refine ⟨x,d,hr,hx,hb,(show P d.succ by rw [← hd]; exact Nat.find_spec he),Nat.find_min he (by omega),?_⟩
  intro ho
  subst kind
  have h1 : P 1 := by
    intro i
    have hi : M (x i) = i.val • x i := mem_eigenspace_iff.mp (hx i)
    rw [chain,pow_one]
    change _ • (M (x i) - i.val • x i) = _
    rw [hi,sub_self,smul_zero]
  have := Nat.find_min' he h1
  omega

def crown (x : circle M ρ → ComplexHistory c) (d : ℕ) :=
  ∑ i, peak M i.val (x i) d

def around (x : circle M ρ → ComplexHistory c) (d : ℕ) (k : ℤ) :=
  ∑ i, geom M i.val (x i) d k

namespace Height

variable (h : Height kind x φ d)
include h

theorem nz (i : circle M ρ) : i.val ≠ 0 :=
  norm_pos_iff.mp (i.property.2.symm ▸ (one_pos.trans_le h.rad))

theorem topRoot (i : circle M ρ) :
    peak M i.val (x i) d ∈ rootSpace .ordinary M i.val := by
  apply Submodule.smul_mem
  apply mem_eigenspace_iff.mpr
  change M _ = _
  rw [chain_step (h.nz i),h.last,add_zero]

theorem crown_ne : crown x d ≠ 0 := by
  intro he
  apply h.alive
  intro i
  have hi := sum_indep (M := M) (fun j => root_le _ _ _ (h.topRoot j)) he i
  exact (smul_eq_zero.mp hi).resolve_left (inv_ne_zero (by exact_mod_cast d.factorial_ne_zero))

theorem group : realPart (crown x d) ∈ modulusSpace .ordinary M ρ := by
  rw [crown, show ∀ u, realPart u = takeReal c u from fun _ => rfl,map_sum]
  exact Submodule.sum_mem _ fun i _ => modulus_real i.property.2 (h.topRoot i)

theorem backZero : around x d 0 = embed c φ := by
  simpa [around,geom,pack_zero] using h.back

theorem next (k : ℤ) : M (around x d k) = around x d (k+1) := by
  unfold around
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => geom_step (h.nz i) (h.last i) _

theorem pure (ho : kind = .ordinary) : realPart (crown x d) = φ := by
  rw [h.ord ho]
  simp [crown,peak,h.back]

theorem ordinary_at (ho : kind = .ordinary) (k : ℤ) :
    realPart (around x d k) ∈ modulusSpace .ordinary M ρ := by
  rw [h.ord ho]
  rw [around, show ∀ u, realPart u = takeReal c u from fun _ => rfl,map_sum]
  apply Submodule.sum_mem
  intro i _
  apply modulus_real i.property.2
  have hi := h.root i
  rw [ho] at hi
  simpa [geom,pack,bin] using (rootSpace .ordinary M i.val).smul_mem (i.val^k) hi

theorem backward (ho : kind = .ordinary) (n : ℕ) :
    ‖realPart (around x d (-(n:ℤ)))‖ ≤ ∑ i, ‖x i‖ := by
  apply (norm_realPart _).trans
  rw [h.ord ho,around]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp [geom,pack,bin,norm_smul,norm_pow,i.property.2]
  exact mul_le_of_le_one_left (norm_nonneg (x i)) (inv_le_one_of_one_le₀ (one_le_pow₀ h.rad))

end Height
end Sp

end CyclicDelay
