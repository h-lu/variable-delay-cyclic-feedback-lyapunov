module

public import Delay.SlowComplement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation
variable {p : Parameters} {k : Constants} {w : RankBounds} {s t a : ℝ}
  {x y : History c} {n m : ℕ} {X Y : Space c}

namespace System

variable (H : System c p k w)

def advance (X : Space c) (s t : ℝ) : Space c := X.map (H.U t s).toLinearMap

theorem mem_advance : x ∈ H.advance X s t ↔ ∃ y ∈ X, H.U t s y = x :=
  Submodule.mem_map

theorem inject (ht : s ≤ t) (hi : ∀ x ∈ X, H.Cone n s x) :
    Function.Injective ((H.U t s).toLinearMap.comp X.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro x he
  exact Subtype.ext (by_contra fun hn => H.live ht (hi _ x.property) hn he)

theorem dim_image (ht : s ≤ t) (hi : ∀ x ∈ X, H.Cone n s x) (hd : Dim X m) :
    Dim (H.advance X s t) m := by
  have := hd.1
  have hr : H.advance X s t = LinearMap.range ((H.U t s).toLinearMap.comp X.subtype) := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
    rfl
  rw [hr]
  exact ⟨inferInstance,(LinearMap.finrank_range_of_inj (H.inject ht hi)).trans hd.2⟩

theorem bijective (ht : s ≤ t) (hi : ∀ x ∈ X, H.Cone n s x) (hd : Dim X m)
    (hd' : Dim Y m) (hm : MapsTo (H.U t s) X Y) : BijOn (H.U t s) X Y := by
  have := hd'.1
  have he : H.advance X s t = Y := Submodule.eq_of_le_of_finrank_eq
    (fun x hx => by
      obtain ⟨z,hz,rfl⟩ := H.mem_advance.mp hx; exact hm hz)
    ((H.dim_image ht hi hd).2.trans hd'.2.symm)
  refine ⟨hm,fun x hx y hy h => ?_,?_⟩
  · exact congrArg Subtype.val (H.inject ht hi (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
  · intro y hy
    exact H.mem_advance.mp (he.symm ▸ hy : y ∈ H.advance X s t)

theorem full_image (ht : s ≤ t) (hx : H.FullPlane n s X) :
    H.FullPlane n t (H.advance X s t) := by
  refine ⟨H.dim_image ht hx.inside hx.dim,?_⟩
  intro x hh
  obtain ⟨y,hy,rfl⟩ := H.mem_advance.mp hh
  exact H.forward ht (hx.inside _ hy)

def past (n : ℕ) (a t : ℝ) : Space c := H.advance (H.seed n (min a t)) (min a t) t

theorem past_full (hn : Level c k.P n) (a t : ℝ) : H.FullPlane n t (H.past n a t) :=
  H.full_image (min_le_right _ _) (H.seed_full hn _)

theorem past_mem (ha : a ≤ t) :
    x ∈ H.past n a t ↔ ∃ y ∈ H.seed n a, H.U t a y = x := by
  rw [past,min_eq_left ha,H.mem_advance]

theorem past_advances (ha : a ≤ s) (ht : s ≤ t) :
    MapsTo (H.U t s) (H.past n a s) (H.past n a t) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (H.past_mem ha).mp hx
  exact (H.past_mem (ha.trans ht)).mpr ⟨y,hy,(H.comp ha ht y).symm⟩

/-- Projection onto the plane advanced from a, along the fixed
complement at t. The clamping in past is inactive for a ≤ t. -/
def P (hn : Level c k.P n) (a t : ℝ) :=
  (H.past n a t).projection (H.slow n t) (H.isCompl hn (H.past_full hn a t))

theorem projected (hn : Level c k.P n) (a t : ℝ) (x : History c) :
    H.P hn a t x ∈ H.past n a t := (Submodule.projectionOnto _ _ (H.isCompl hn
      (H.past_full hn a t)) x).property

theorem residual (hn : Level c k.P n) (a t : ℝ) (x : History c) :
    x-H.P hn a t x ∈ H.slow n t := Submodule.sub_projection_mem _ _

theorem P_kills (hn : Level c k.P n) (a : ℝ) (hx : x ∈ H.slow n t) :
    H.P hn a t x = 0 := Submodule.projection_apply_of_mem_right _ hx

theorem P_fixes (hn : Level c k.P n) (hx : x ∈ H.past n a t) :
    H.P hn a t x = x := Submodule.projection_apply_of_mem_left _ hx

theorem P_comm (hn : Level c k.P n) (ha : a ≤ s) (ht : s ≤ t) (x : History c) :
    H.P hn a t (H.U t s x) = H.U t s (H.P hn a s x) := by
  have hh := H.P_kills hn a (H.slow_map hn ht (H.residual hn a s x))
  rw [map_sub,map_sub,H.P_fixes hn (H.past_advances ha ht (H.projected hn a s x))] at hh
  exact sub_eq_zero.mp hh

end System


end CyclicDelay
