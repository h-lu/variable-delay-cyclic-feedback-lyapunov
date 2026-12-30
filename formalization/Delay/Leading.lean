module

public import Delay.PastLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation
variable {p : Parameters} {k : Constants} {w : RankBounds} {s t a : ℝ}
  {x y : History c} {n : ℕ}

namespace System

variable (H : System c p k w)

def lead (n : ℕ) (t : ℝ) : Space c :=
  if hn : Level c k.P n then
    { carrier := {x | Tendsto (H.projectionSeq hn t x) atTop (𝓝 x)}
      zero_mem' := by
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
          (map_zero (H.P hn (-i) t)).symm)
      add_mem' := by
        intro x y hx hy
        exact ((show Tendsto (H.projectionSeq hn t x) atTop (𝓝 x) from hx).add
          (show Tendsto (H.projectionSeq hn t y) atTop (𝓝 y) from hy)).congr'
          (Eventually.of_forall fun i => (map_add (H.P hn (-i) t) x y).symm)
      smul_mem' := by
        intro r x hx
        exact ((show Tendsto (H.projectionSeq hn t x) atTop (𝓝 x) from hx).const_smul r).congr'
          (Eventually.of_forall fun i => (map_smul (H.P hn (-i) t) r x).symm) }
  else ⊥

theorem mem_lead (hn : Level c k.P n) :
    x ∈ H.lead n t ↔ Tendsto (H.projectionSeq hn t x) atTop (𝓝 x) := by
  rw [lead,dite_eq_left hn]; rfl

theorem lead_in (hn : Level c k.P n) (hx : x ∈ H.lead n t) : H.Cone n t x :=
  (H.cone_closed n t).mem_of_tendsto ((H.mem_lead hn).mp hx)
    (Eventually.of_forall fun i => (H.past_full hn (-i) t).inside _ (H.projected hn (-i) t x))

theorem lead_decomp (hn : Level c k.P n) (t : ℝ) (x : History c) :
    ∃ z ∈ H.lead n t, x-z ∈ H.slow n t := by
  obtain ⟨z,hz⟩ := H.projection_limit hn t x
  have hh : x-z ∈ H.slow n t := (H.slow_closed hn t).mem_of_tendsto (hz.const_sub x)
    (Eventually.of_forall fun i => H.residual hn (-i) t x)
  refine ⟨z,(H.mem_lead hn).mpr (hz.congr' ?_),hh⟩
  apply Eventually.of_forall
  intro i
  exact sub_eq_zero.mp ((map_sub (H.P hn (-i) t) x z).symm.trans (H.P_kills hn (-i) hh))

theorem lead_compl (hn : Level c k.P n) (t : ℝ) : IsCompl (H.lead n t) (H.slow n t) := by
  refine ⟨H.disjoint_slow hn (fun _ => H.lead_in hn),codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  intro x _
  obtain ⟨z,hz,hh⟩ := H.lead_decomp hn t x
  exact Submodule.mem_sup.mpr ⟨z,hz,x-z,hh,add_sub_cancel _ _⟩

theorem lead_dim (hn : Level c k.P n) (t : ℝ) : Dim (H.lead n t) (rankAt H.d.η n) := by
  obtain ⟨hf,hb⟩ := (Classical.choose_spec H.planes n hn t).2.2.2.1 (H.lead n t)
    (fun _ => H.lead_in hn)
  let P := (H.lead n t).projectionOnto (H.slow n t) (H.lead_compl hn t)
  have hi : Function.Injective (P.comp (H.seed n t).subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x he
    have hh : x.val ∈ H.slow n t := by
      rw [← Submodule.projection_apply_eq_zero_iff (H.lead_compl hn t)]
      exact congrArg (fun z : H.lead n t => z.val) he
    exact Subtype.ext (by_contra fun h => H.slow_out hn hh ⟨h,H.seed_in hn x.property⟩)
  refine ⟨hf,le_antisymm hb ?_⟩
  rw [← (H.seed_dim hn t).2]
  exact LinearMap.finrank_le_finrank_of_injective hi

theorem lead_full (hn : Level c k.P n) (t : ℝ) : H.FullPlane n t (H.lead n t) :=
  ⟨H.lead_dim hn t,fun _ => H.lead_in hn⟩

theorem lead_map (hn : Level c k.P n) (ht : s ≤ t) :
    MapsTo (H.U t s) (H.lead n s) (H.lead n t) := by
  intro x hx
  have hh := (H.U t s).continuous.continuousAt.tendsto.comp ((H.mem_lead hn).mp hx)
  apply (H.mem_lead hn).mpr (hh.congr' ?_)
  filter_upwards [past_time s] with i hi
  exact (H.P_comm hn hi ht x).symm

theorem lead_bij (hn : Level c k.P n) (ht : s ≤ t) :
    BijOn (H.U t s) (H.lead n s) (H.lead n t) :=
  H.bijective ht (fun _ => H.lead_in hn) (H.lead_dim hn _) (H.lead_dim hn _) (H.lead_map hn ht)

end System


end CyclicDelay
