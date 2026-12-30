module

public import Delay.Moving

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic.Limit
open Envelope

variable {p : Parameters} {d : ℕ → Trial c p} {x : ℕ → Curve c} {η : Arguments c} {y : Curve c}
  {a z s t C σ B : ℝ} {i : Row c} (h : Limit d x η y)
include h

theorem ac (hr : ∀ᶠ n in along, (d n).run (x n) a z) (i : Row c) :
    AbsolutelyContinuousOnInterval (fun u => y u i) a z := by
  have haz := hr.exists.choose_spec.1
  obtain ⟨B,hB,hB'⟩ := h.path.history.bounded (continuous_segment y) a z
  have hk : 0 ≤ 4*p.bounds.M*B := by have := p.bounds.pos; positivity
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨_,hk⟩)
  apply LipschitzOnWith.of_dist_le_mul
  rw [uIcc_of_le haz]
  intro u hu v hv
  exact le_of_tendsto (((h.path.row i).at_point u).dist ((h.path.row i).at_point v))
    ((hr.and hB').mono fun n hn => by
      rw [dist_eq_norm,Real.dist_eq u v]
      exact (norm_le_pi_norm (x n u - x n v) i).trans
        ((d n).law_bounds.increment hn.1 hn.2 hu hv))

theorem local_cap (i : Row c) (σ : ℝ) (hσ : |σ| = 1)
    (hc : cap p.bounds σ (y s i) (gatedLeft η y i s) (drive η y i s) < C) :
    ∃ l r, s ∈ Ioo l r ∧ ∀ᶠ n in along, ∀ᵐ v, v ∈ Icc l r →
      σ*(d n).mainTerm (0 < lag η i s) (x n) i v ≤ C := by
  let drop := 0 < lag η i s
  have hleft : Continuous (fun t => if drop then 0 else left y i t) := by
    by_cases he : drop
    · simp only [ite_eq_left he]; exact continuous_const
    · simp only [ite_eq_right he]; exact continuous_left y i
  have hv := continuous_coord y i
  have hr := h.reg.clocks.continuous_drive y i
  have hC := (h.speed drop σ i).near (P := fun v => v < C) (by
    unfold cap Envelope.center width
    fun_prop) (gt_mem_nhds hc)
  obtain ⟨l,r,hs,he⟩ := hC
  refine ⟨l,r,hs,?_⟩
  filter_upwards [he] with n hn
  filter_upwards [trial_cap (d n) drop (x n) i hσ] with v hv'
  exact fun hw => hv'.trans (hn v hw).le

theorem lag_small (i : Row c) (s : ℝ) :
    ∀ᶠ t in 𝓝[>] s, ∀ᶠ n in along, 0 < lag η i s → (d n).η.read i t ≤ s := by
  by_cases he : 0 < lag η i s
  · have hh : ∀ᶠ t in 𝓝 s, η.read i t < s :=
      (h.reg.clocks i).1.continuousAt.tendsto.eventually_lt_const (sub_pos.mp he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hh] with t ht
    exact (((h.clocks i).at_point t).eventually_lt_const ht).mono fun _ h' _ => h'.le
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ hh => (he hh).elim

theorem velocity (hr : ∀ᶠ n in along, (d n).run (x n) a z) (hs : s ∈ Ioo a z)
    (hd : DifferentiableAt ℝ (fun v => y v i) s) : Velocity p.bounds η y i s := by
  intro σ hσ
  refine le_of_forall_gt fun M hM => ?_
  obtain ⟨C,hC,hC'⟩ := exists_between hM
  obtain ⟨l,r,hlr,he⟩ := h.local_cap i σ hσ hC
  obtain ⟨B,_,hB⟩ := h.path.history.bounded (continuous_segment y) a z
  have ht := ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsGT_le_nhdsNE s)).const_mul σ
  apply lt_of_le_of_lt (le_of_tendsto ht _) hC'
  filter_upwards [Ioc_mem_nhdsGT hs.2,Ioc_mem_nhdsGT hlr.2,
    Ioc_mem_nhdsGT (lt_add_of_pos_right s c.hr),h.lag_small i s] with t ht ht' htr hlag
  rw [slope_def_field,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr ht.1),mul_comm C]
  have h₁ := (((h.path.row i).at_point t).sub ((h.path.row i).at_point s)).const_mul σ
  have h₂ := (((h.small.const_mul 2).mul_const B).const_add ((t-s)*C))
  rw [mul_zero,zero_mul,add_zero] at h₂
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [hr,he,hB,hlag] with n hn hn' hb hg
  exact Trial.increment hn (0 < lag η i s) i hσ hs.1.le ht.1.le ht.2
    (w := t) (by linarith [htr.2]) hg le_rfl (fun _ hv => hb _ (Icc_subset_Icc hs.1.le ht.2 hv))
    (hn'.mono fun _ hv hu => hv (Icc_subset_Icc hlr.1.le ht'.2 hu))

/-- An exact solution on every fixed interval covered eventually. The selector
is the same on overlapping intervals, including on an exhaustion of ℝ. -/
theorem equation (hr : ∀ᶠ n in along, (d n).run (x n) a z) :
    ExactOn η (chooseCoeff p.bounds η y) p.bounds y a z := by
  have ha := hr.exists.choose_spec.1
  refine ⟨h.reg.clocks,chosen_bounds _ h.reg.clocks _,chosen_gate _ _ _,ha,fun i => ⟨h.ac hr i,?_⟩⟩
  have hd := (h.ac hr i).ae_differentiableAt
  rw [uIcc_of_le ha] at hd
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hd,volume.ae_ne a,volume.ae_ne z] with s hs hl hr'
  intro hsz
  have hv := h.velocity hr ⟨hsz.1.lt_of_ne hl.symm,hsz.2.lt_of_ne hr'⟩ (hs hsz)
  rw [hv.chosen]
  exact (hs hsz).hasDerivAt

end Asymptotic.Limit

end CyclicDelay
