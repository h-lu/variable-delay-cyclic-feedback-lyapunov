module

public import Delay.Selection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic

variable {E X : Type} [TopologicalSpace E] [NormedAddCommGroup X]
  {f : ℕ → ℝ → E} {g : ℝ → E} {t s : ℝ} {u : ℕ → ℝ}

theorem Vary.near (h : Vary f g) (hg : Continuous g) {P : E → Prop}
    (hp : ∀ᶠ z in 𝓝 (g t), P z) :
    ∃ a b, t ∈ Ioo a b ∧ ∀ᶠ n in along, ∀ v ∈ Icc a b, P (f n v) := by
  have he : ∀ᶠ v in 𝓝 t, ∀ᶠ z in 𝓝 (g v), P z :=
    hg.continuousAt.eventually hp.eventually_nhds
  obtain ⟨l,r,ht,hh⟩ := he.exists_Ioo_subset
  obtain ⟨a,ha,ha'⟩ := exists_between ht.1
  obtain ⟨b,hb,hb'⟩ := exists_between ht.2
  refine ⟨a,b,⟨ha',hb⟩,compact_all isCompact_Icc ?_⟩
  intro x hx u hu _
  exact (h hu).eventually (hh ⟨ha.trans_le hx.1,hx.2.trans_lt hb'⟩)

theorem Vary.bounded {f : ℕ → ℝ → X} {g : ℝ → X} (h : Vary f g) (hg : Continuous g)
    (a b : ℝ) : ∃ C ≥ (0:ℝ), ∀ᶠ n in along, ∀ v ∈ Icc a b, ‖f n v‖ ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hg.norm.continuousOn
  refine ⟨|B|+1,by positivity,compact_all isCompact_Icc ?_⟩
  intro x hx u hu _
  have hp : ‖g x‖ < |B|+1 :=
    ((hB (mem_image_of_mem _ hx)).trans (le_abs_self _)).trans_lt (lt_add_one _)
  exact ((h hu).norm.eventually_lt_const hp).mono fun _ h' => h'.le

theorem Vary.to_map {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {f : ℕ → C(S,X)} {g : C(S,X)}
    (h : Vary (fun n => ⇑(f n)) g) : Tendsto f along (𝓝 g) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε hε
  apply along_all
  intro v
  obtain ⟨x,hx⟩ := finite_limit v
  have he := (g.continuous.continuousAt.tendsto.comp hx).dist (h hx)
  rw [dist_self] at he
  exact he.eventually_lt_const hε

variable {x : ℕ → Curve c} {y : Curve c}

abbrev Paths (x : ℕ → Curve c) (y : Curve c) := Vary (fun n => ⇑(x n)) y

theorem Paths.row (h : Paths x y) (i : Row c) :
    Vary (fun n t => x n t i) (fun t => y t i) :=
  fun _ _ hu => tendsto_pi_nhds.mp (h hu) i

theorem Paths.history (h : Paths x y) :
    Vary (fun n => segment (x n)) (segment y) := by
  have : Nonempty (Window c) := ⟨origin c⟩
  intro t u hu
  apply Vary.to_map
  intro w v hv
  exact h (hu.add (continuous_subtype_val.continuousAt.tendsto.comp hv))

theorem Paths.pred (h : Paths x y) (i : Row c) :
    Vary (fun n => Envelope.left (x n) i) (Envelope.left y i) := by
  by_cases hi : i.val = 0
  · intro t u hu
    simp only [Envelope.left,ite_eq_left hi]; exact tendsto_const_nhds
  · intro t u hu
    simp only [Envelope.left,ite_eq_right hi]
    exact h.row _ hu

variable {p : Parameters} {d : ℕ → Trial c p} {η : Arguments c}

structure Limit (d : ℕ → Trial c p) (x : ℕ → Curve c) (η : Arguments c) (y : Curve c) : Prop where
  reg : Regular p η
  clocks : ClockConvergence (fun n => (d n).η) η
  path : Paths x y
  small : Tendsto (fun n => (d n).ν) along (𝓝 0)

namespace Limit
variable (h : Limit d x η y)
include h

theorem actual : ClockConvergence (fun n => (d n).ξ) η := by
  intro i t v hv
  apply (h.clocks i hv).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h.small
  rw [dist_comm,Real.dist_eq]
  exact ((d n).actual i).2 _

theorem input (i : Row c) : Vary (fun n => drive (d n).ξ (x n) i) (drive η y i) :=
  fun _ _ ht => (h.path.row (sender i) (h.actual (sender i) ht)).const_mul (rowSign i)

theorem speed (drop : Prop) (σ : ℝ) (i : Row c) :
    Vary (fun n t => Envelope.cap p.bounds σ (x n t i)
      (if drop then 0 else Envelope.left (x n) i t) (drive (d n).ξ (x n) i t))
      (fun t => Envelope.cap p.bounds σ (y t i)
      (if drop then 0 else Envelope.left y i t) (drive η y i t)) := by
  intro t v hv
  have hv' := h.path.row i hv
  have hr := h.input i hv
  have hl : Tendsto (fun n => if drop then 0 else Envelope.left (x n) i (v n))
      along (𝓝 (if drop then 0 else Envelope.left y i t)) := by
    by_cases hd : drop
    · simp only [ite_eq_left hd]; exact tendsto_const_nhds
    · simp only [ite_eq_right hd]; exact h.path.pred i hv
  exact (((hl.const_mul _).add (hr.const_mul _)).const_mul _).add
    (((hv'.abs.const_mul _).add (hl.abs.const_mul _)).add (hr.abs.const_mul _))

end Limit

end Asymptotic

end CyclicDelay
