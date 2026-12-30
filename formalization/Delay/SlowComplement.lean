module

public import Delay.Avoidance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation Asymptotic

variable {p : Parameters} {k : Constants} {w : RankBounds} {s t : ℝ}
  {x y : History c} {n : ℕ} {X : Space c}

namespace System

variable (H : System c p k w)

structure FullPlane (n : ℕ) (s : ℝ) (X : Space c) : Prop where
  dim : Dim X (rankAt H.d.η n)
  inside : ∀ x ∈ X, H.Cone n s x

theorem seed_full (hn : Level c k.P n) (s : ℝ) : H.FullPlane n s (H.seed n s) :=
  ⟨H.seed_dim hn s,fun _ => H.seed_in hn⟩

theorem angle_slow (hn : Level c k.P n) (hi : H.Cone n s x) (hy : y ∈ H.slow n s) :
    ‖x‖ ≤ A p k w * ‖x+y‖ ∧ ‖y‖ ≤ A p k w * ‖x+y‖ :=
  H.angle hn hi ((H.mem_slow hn).mp hy _ (le_add_of_nonneg_right H.Dpos.le))

theorem disjoint_slow (hn : Level c k.P n) (hi : ∀ x ∈ X, H.Cone n s x) :
    Disjoint X (H.slow n s) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  exact by_contra fun he => H.slow_out hn hy ⟨he,hi _ hx⟩

/-- At a finite horizon solve the terminal moment equation in the
given plane. Nonextinction ensures the map on this plane is invertible. -/
theorem finite_horizon (hn : Level c k.P n) (hX : H.FullPlane n s X) (ht : s ≤ t)
    (y : History c) : ∃ x : X, H.Outside n t (H.U t s (y-x.val)) := by
  let M := Moment.map H.d.η n t
  let Q := M.comp (H.U t s).toLinearMap
  let R := Q.comp X.subtype
  have := hX.dim.1
  have hi : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro x he
    have hz := H.avoid ht (H.null_moments hn (x := H.U t s x.val) he)
    exact Subtype.ext (by_contra fun hg => hz ⟨hg,hX.inside _ x.property⟩)
  have hs : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hX.dim.2,Module.finrank_pi,Fintype.card_fin])).mp hi
  obtain ⟨x,hx⟩ := hs (Q y)
  refine ⟨x,H.null_moments hn ?_⟩
  change Q (y-x.val) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hx.symm

theorem decompose (hn : Level c k.P n) (hX : H.FullPlane n s X) (y : History c) :
    ∃ x ∈ X, y-x ∈ H.slow n s := by
  let T (j : ℕ) := s+k.D+j
  have ht (j : ℕ) : s+k.D ≤ T j := le_add_of_nonneg_right (Nat.cast_nonneg j)
  choose x hx using fun j => H.finite_horizon hn hX
    ((le_add_of_nonneg_right H.Dpos.le).trans (ht j)) y
  have hb (j : ℕ) : ‖x j‖ ≤ A p k w * ‖y‖ := by
    have ho := H.backward (le_add_of_nonneg_right H.Dpos.le) (ht j) (hx j)
    have hh := (H.angle hn (hX.inside _ (x j).property) ho).1
    rw [add_sub_cancel] at hh
    exact hh
  have := hX.dim.1
  have := FiniteDimensional.proper ℝ X
  obtain ⟨z,he⟩ := bounded_limit (Eventually.of_forall hb)
  refine ⟨z.val,z.property,H.limit_slow hn (tendsto_const_nhds.sub
    (continuous_subtype_val.continuousAt.tendsto.comp he)) ?_⟩
  intro v hv
  filter_upwards [along_large (v-s)] with j hj
  have hl : v ≤ T j := by unfold T; linarith [H.Dpos]
  exact H.backward hv hl (hx j)

theorem isCompl (hn : Level c k.P n) (hX : H.FullPlane n s X) :
    IsCompl X (H.slow n s) := by
  refine ⟨H.disjoint_slow hn hX.inside,codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  intro y _
  obtain ⟨x,hx,hy⟩ := H.decompose hn hX y
  exact Submodule.mem_sup.mpr ⟨x,hx,y-x,hy,add_sub_cancel _ _⟩

theorem complement (hn : Level c k.P n) (hX : H.FullPlane n s X) :
    Complement X (H.slow n s) (L p k w) := by
  have := hX.dim.1
  refine ⟨X.isClosed_of_finiteDimensional,H.slow_closed hn s,H.isCompl hn hX,?_⟩
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := H.angle_slow hn (hX.inside _ hx) hy
  have hh := mul_le_mul_of_nonneg_right H.rates.A_le_L (norm_nonneg (x+y))
  exact ⟨h₁.trans hh,h₂.trans hh⟩

end System


end CyclicDelay
