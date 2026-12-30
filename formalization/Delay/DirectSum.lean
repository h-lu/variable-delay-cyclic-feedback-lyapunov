module

public import Delay.Layers

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {p : Parameters} {k : Constants} {w : RankBounds} {s : ℝ}
  {x : History c} {n j : ℕ}

namespace System
variable (H : System c p k w)

theorem below_prior (hn : Level c k.P n) (hj : Level c k.P j) (h : j < n) (s : ℝ) :
    H.layer j s ≤ H.prior n s := by
  have he := hn.distance hj.1 h
  have hp : 2 ≤ n := by omega
  rw [prior,ite_eq_right (not_lt.mpr hp)]
  exact (H.layer_le _ _).trans (H.nested (hn.prior hp) hj (by omega) s).1

theorem above_slow (hn : Level c k.P n) (hj : Level c k.P j) (h : n < j) (s : ℝ) :
    H.layer j s ≤ H.slow n s := by
  have he := hj.distance hn.1 h
  have hp : 2 ≤ j := by omega
  rw [layer,block,ite_eq_right (not_lt.mpr hp)]
  exact inf_le_right.trans (H.nested (hj.prior hp) hn (by omega) s).2

theorem disjoint_rest (hn : Level c k.P n) (s : ℝ) :
    Disjoint (H.layer n s) (H.prior n s ⊔ H.slow n s) := by
  rw [Submodule.disjoint_def]
  rintro x hx he
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp he
  have hz' : z ∈ H.lead n s := by
    have hh := (H.lead n s).sub_mem ((H.layer_le n s) hx) ((H.prior_le hn s) hy)
    rwa [add_sub_cancel_left] at hh
  have hz0 := Submodule.disjoint_def.mp (H.lead_compl hn s).disjoint _ hz' hz
  rw [hz0,add_zero] at hx ⊢
  exact Submodule.disjoint_def.mp (H.layer_disjoint hn s) _ hy hx

theorem independent (hn : Level c k.P n) (s : ℝ) :
    iSupIndep (fun i : {j : ℕ // Level c n j} => H.layer i.val s) := by
  have hg (i : {j : ℕ // Level c n j}) : Level c k.P i.val :=
    ⟨i.property.1,i.property.2.trans hn.2⟩
  rw [iSupIndep_def]
  intro i
  apply (H.disjoint_rest (hg i) s).mono_right
  refine iSup_le fun j => iSup_le fun h => ?_
  rcases lt_or_gt_of_ne (show j.val ≠ i.val from mt Subtype.ext h) with hl|hl
  · exact (H.below_prior (hg i) (hg j) hl s).trans le_sup_left
  exact (H.above_slow (hg i) (hg j) hl s).trans le_sup_right

theorem layer_span (hn : Level c k.P n) (s : ℝ) :
    H.lead n s = ⨆ i : {j : ℕ // Level c n j}, H.layer i.val s := by
  let X := ⨆ i : {j : ℕ // Level c n j}, H.layer i.val s
  have he (j : ℕ) (hj : Level c n j) : H.lead j s ≤ X := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rw [← H.layer_sup (show Level c k.P j from ⟨hj.1,hj.2.trans hn.2⟩)]
      apply sup_le _ (le_iSup (fun i : {j : ℕ // Level c n j} => H.layer i.val s) ⟨j,hj⟩)
      unfold prior
      split
      · exact bot_le
      next hh => exact ih (j-2) (by omega) (hj.prior (by omega))
  refine le_antisymm (he _ ⟨hn.1,le_rfl⟩) (iSup_le fun i => ?_)
  exact (H.layer_le _ _).trans
    (H.nested hn ⟨i.property.1,i.property.2.trans hn.2⟩ i.property.2 s).1

theorem layer_value (hn : Level c k.P n) (hx : x ∈ H.layer n s) (he : x ≠ 0) :
    H.V s x = (n:ℕ∞) := by
  have hi := H.lead_in hn ((H.layer_le _ _) hx)
  obtain ⟨j,hj,hpar,hv⟩ := H.common.1 _ _ (lt_of_le_of_lt hi (ENat.natCast_lt_top n))
  have hle := ENat.natCast_le_natCast.mp (hv.symm.trans_le hi)
  rcases hle.lt_or_eq with h|rfl
  · have hs := H.above_slow ⟨hpar,hj⟩ hn h s hx
    exact (H.slow_out ⟨hpar,hj⟩ hs ⟨he,hv.le⟩).elim
  exact hv

theorem layer_separation (hn : Level c k.P n) (hx : x ∈ H.layer n s) (he : x ≠ 0) :
    Separated H.d.η H.ξ k.γ s x := by
  have ht := sub_le_self s H.Dpos.le
  obtain ⟨y,hy,hx'⟩ := (H.layer_bij hn ht).surjOn hx
  have hy' : y ≠ 0 := by rintro rfl; rw [map_zero] at hx'; exact he hx'.symm
  obtain ⟨z,hz,hf,hh⟩ := H.rep.trajectory (s-k.D) y
  have hg := (hh _ ht).symm.trans hx'
  have hv := H.layer_value hn hx he
  have hp : Plateau H.run H.V k.D z s := by
    refine ⟨hf _ ht,by rwa [hg],by rw [hz,hg,hv,H.layer_value hn hy hy'],
      by rw [hg,hv]; exact ENat.natCast_lt_top _⟩
  exact hg ▸ (H.endpoints hp).2

end System


end CyclicDelay
