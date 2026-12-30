module

public import Delay.FullScore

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

namespace FullPlan
variable {f} (p : f.FullPlan) {m : ℕ}


theorem decrease : Nonincrease (Solves (rhs f.q f.η)) p.index := by
  intro x s t hx
  apply p.compare.mpr
  rw [← p.fixed.forward hx]
  exact p.shifted (sub_nonneg.mpr hx.1) _

theorem homogeneous : Homogeneous p.index := by
  intro s φ α ha
  apply le_antisymm (p.compare.mpr (p.scale _ _))
  apply p.compare.mpr
  simpa only [inv_smul_smul₀ ha] using p.scale (α • φ) α⁻¹

theorem at_plateau (h : Plateau (Solves (rhs f.q f.η)) p.index f.T x t) :
    ∃ j, j ≤ p.score (segment x t) ∧ p.score (segment x t) = p.offset j ∧
      f.Tube (p.R j) (p.δ j) (segment x (t-f.T)) ∧
      f.Last p.R j (p.δ j) (segment x t) := by
  have he := le_antisymm (p.compare.mp h.2.2.1.le) (p.compare.mp h.2.2.1.ge)
  have hu := p.fixed.through h.1
  have hz : f.evalTime f.T (segment x (t-f.T)) ≠ 0 := hu ▸ h.2.1
  obtain ⟨j,hj,hj',hh⟩ := p.stuck hz (he.trans (congrArg p.score hu.symm))
  rw [he] at hj hj'
  rw [hu] at hh
  exact ⟨j,hj,hj',hh⟩

theorem local_end (h : Plateau (Solves (rhs f.q f.η)) p.index f.T x t) :
    LocallyConstantAt p.index t (segment x t) := by
  obtain ⟨j,_,hj,hh,_⟩ := p.at_plateau h
  have hu := p.fixed.through h.1
  have he := hh.interior p.fixed (p.Rpos j) (p.pos j) (show
    f.evalTime f.T (segment x (t-f.T)) ≠ 0 by rw [hu]; exact h.2.1)
  rw [hu] at he
  have hn : p.index t (segment x t) = (p.value (segment x t):ℕ∞) := rfl
  have ho := continuous_snd.continuousAt.tendsto (x := (t,segment x t))
  filter_upwards [p.closed_values.no_lower hn,ho.eventually he] with z hz he'
  exact le_antisymm (p.compare.mpr ((p.inside_le he').trans_eq hj.symm)) hz

theorem margins : AllMargins (Solves (rhs f.q f.η)) f.η p.index f.T := by
  intro k
  choose g hg hh using fun j => Tube.gain f (p.Rpos j) (p.pos j)
  obtain ⟨j,hj,hmin⟩ := (finite_Iic k).isCompact.exists_isMinOn
    ⟨k,mem_Iic.mpr le_rfl⟩ (f := fun i => min (p.δ i) (g i)) (continuous_of_discreteTopology.continuousOn)
  refine ⟨_,lt_min (p.pos j) (hg j),fun x t hx hk => ?_⟩
  obtain ⟨m,hm,_,ht,hl⟩ := p.at_plateau hx
  have hm' : m ≤ k := by
    change (p.value (segment x t) : ℕ∞) ≤ (k:ℕ∞) at hk
    rw [ENat.natCast_le_natCast,value] at hk
    omega
  have hb := le_min_iff.mp (show min (p.δ j) (g j) ≤ min (p.δ m) (g m) from hmin hm')
  constructor
  · have he := hh m _ ht
    rw [p.fixed.through hx.1] at he
    exact (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)).trans he
  intro i
  rw [p.fixed.obs]
  exact (mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _)).trans ((p.good m _ hx.2.1 hl i).1)

theorem drop : Drop (Solves (rhs f.q f.η)) f.η p.index f.T := by
  rintro x t hx hn hf ⟨i,hi⟩
  apply lt_of_le_of_ne (p.decrease _ _ _ hx)
  intro he
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hf.ne
  obtain ⟨b,hb,hh⟩ := p.margins k
  have hu := (hh x t ⟨hx,hn,he.symm,hf⟩ hk.ge).2 i
  rw [hi,norm_zero] at hu
  exact (mul_pos hb (norm_pos_iff.mpr hn)).not_ge hu

theorem full : FullIndex f.q f.η p.index :=
  ⟨fun _ _ => rfl,p.homogeneous,p.closed_values,fun _ x => ⟨_,p.value_parity x,rfl⟩,
    p.decrease,f.T,f.Tpos,p.drop,fun _ _ => p.local_end,p.margins⟩

end FullPlan

theorem all_histories (hs : f.Stationary) (hi : {z | Multiplier f.baseM z}.Infinite)
    (he : f.Extinct) (hd : f.Detects) : ∃ V, FullIndex f.q f.η V := by
  obtain ⟨p⟩ := f.full_plan hs hi he hd
  exact ⟨p.index,p.full⟩

end Floquet

end CyclicDelay
