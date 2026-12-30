module

public import Delay.Crossing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z s t τ : ℝ} {T : Set (Sample c)}

theorem common_path (η : Arguments c) (i : Row c) (ha : a < s) (hs : s ≤ z) :
    PathAt η (commonTime c) i s a z :=
  ⟨common_feasible _,fun _ => rfl,fun _ => continuous_id,fun _ _ h _ => h,fun _ => ha,fun _ => hs⟩

theorem closing_open (hη : Clocks η) (hw : η.read (first c) s < s)
    (h₀ : x (η.read (first c) s) (first c) = 0)
    (hT : T.Finite) (hs : T ⊆ atTime η x s)
    (he : ∀ᶠ r in 𝓝[>] (η.read (first c) s), τ*x r (first c) < 0) :
    ∀ᶠ u in 𝓝[<] s, RightWitness η (commonTime c u) x (lastRow c) (τ*c.δ)
      (project η (commonTime c u) x '' T) := by
  have hp : ∀ᶠ r in 𝓝[>] (η.read (first c) s), ∀ p ∈ T, p.row = first c → r ≤ p.time := by
    apply hT.eventually_all.mpr
    intro p hp
    by_cases hr : p.row = first c
    · have ht := earlier_first hs h₀ _ hp hr
      filter_upwards [Ioo_mem_nhdsGT ht] with r hu using fun _ => hu.2.le
    · exact Eventually.of_forall fun _ h => (hr h).elim
  obtain ⟨r,hr,hp',hr₁,hr₂⟩ := (he.and (hp.and (Ioo_mem_nhdsGT hw))).exists
  filter_upwards [Ioo_mem_nhdsLT hr₂] with u hu
  have hru := ((hη _).2 hu.2).trans hr₁
  refine ⟨firstCopy x r,⟨⟨hru.le,hu.1.le⟩,rfl⟩,?_,?_,?_⟩
  · rw [toRight_last]; exact firstCopy_mono _ hru.le
  · rw [firstCopy_val,← mul_assoc,delta_twice]; exact hr
  · rw [toRight_last]
    exact clear_first (no_early_pin hp' hu.1.le)

theorem closing_collapsed (hw : η.read (first c) s = s)
    (h₀ : x (η.read (first c) s) (first c) = 0)
    (hs : T ⊆ atTime η x s)
    (he : ∀ᶠ r in 𝓝[<] (η.read (first c) s), τ*drive η x (first c) r < 0) :
    ∀ᶠ u in 𝓝[<] s, RightWitness η (commonTime c u) x (lastRow c) (τ*c.δ)
      (project η (commonTime c u) x '' T) := by
  have hn (p : Sample c) (hp : p ∈ T) (hr : p.row = first c) : False := by
    have hh : η.read (first c) s < p.time := earlier_first hs h₀ _ hp hr
    rw [hw] at hh
    exact hh.not_ge (hs hp).1.1.2
  rw [hw] at he
  filter_upwards [he] with u hu
  let d := commonTime c u
  let D := toRight η d x (first c)
  have hd := common_feasible η u
  have hv : D.next.val = c.δ * drive η x (first c) u := by
    simp [D,toRight,d,commonTime,Mark.next,Mark.val,entry,first_not_last,drive,
      (successor_nonlast _ (first_not_last c)).2]
  refine ⟨D.next,right_available hd _ _,?_,?_,?_⟩
  · rw [toRight_last]
    have ht : first c < sender (first c) := by
      rw [Fin.lt_def,(successor_nonlast _ (first_not_last c)).1]
      omega
    exact mark_le.mpr (.inr ⟨by simp [D,toRight,firstCopy,Mark.next,first_not_last],
      loc_le.mpr (.inl ht)⟩)
  · rw [hv,← mul_assoc,delta_twice]; exact hu
  · rw [toRight_last]
    apply clear_collapsed _ (project_available hd _ _)
    rintro p ⟨p,hp,rfl⟩
    exact hn p hp

theorem Flat.closing (h : Flat η q b x a z)
    (ha : a < η.read (first c) s) (hs : s ≤ z)
    (h₁ : x s (lastRow c) = 0) (h₂ : x (η.read (first c) s) (first c) = 0)
    (hd : drive η x (first c) (η.read (first c) s) ≠ 0) : False := by
  obtain ⟨τ,hτ,hn⟩ := orient_neg hd
  have he : ∀ᶠ v in 𝓝[<] (η.read (first c) s), τ*drive η x (first c) v < 0 :=
    ((continuous_const.mul (h.clocks.continuous_drive x _)).continuousAt.eventually_lt
      continuousAt_const hn).filter_mono nhdsWithin_le_nhds
  have hw := sub_nonpos.mp (η.band (first c) s).2
  have hp := common_path η (lastRow c) (ha.trans_le hw) hs
  apply h.right_witness_excludes hp _ h₁ _
    (show |τ*c.δ| = 1 by rw [abs_mul,hτ,delta_modulus,mul_one])
    (show τ = τ*c.δ*rowSign (lastRow c) by rw [(successor_last c).2,delta_twice])
  · rw [(successor_last c).1]; exact he.mono fun _ hv => hv.le
  · rw [(successor_last c).1]; exact he.frequently
  · intro T hT hsub
    rcases hw.lt_or_eq with hl|hl
    · exact closing_open h.clocks hl h₂ hT hsub
        ((h.toExactOn.cross_first ha (hl.le.trans hs) h₂ hτ hn).2 (hl.trans_le hs))
    · exact closing_collapsed hl h₂ hsub he
  all_goals rwa [(successor_last c).1]

end Variation

end CyclicDelay
