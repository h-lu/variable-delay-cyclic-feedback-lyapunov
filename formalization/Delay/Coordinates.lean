module

public import Delay.DoubleLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp

open Module End Asymptotic
variable {M : ComplexOperator c} {A : History c →L[ℝ] History c}

abbrev AtLeastOne (M : ComplexOperator c) := values M 1
abbrev Parts (M : ComplexOperator c) := AtLeastOne M → ComplexHistory c

theorem value_ne (i : AtLeastOne M) : i.val ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le i.property.2)

def Valid (x : Parts M) := ∀ i, x i ∈ rootSpace .generalized M i.val

def step (x : Parts M) (n : ℕ) : Parts M := fun i => (M^n) (x i)

variable {x : Parts M}

theorem Valid.step (hx : Valid x) (n : ℕ) : Valid (Sp.step x n) := by
  intro i
  exact mapsTo_maxGenEigenspace_of_comm
    (comm_lin ((Commute.refl M).pow_right n)) i.val (hx i)

theorem Valid.scale (hx : Valid x) (a : ℝ) : Valid (a • x) :=
  fun i => Submodule.smul_of_tower_mem _ a (hx i)

theorem Valid.end_of_chain (h : Slice A M 1) (hx : Valid x) (i : AtLeastOne M) :
    chain M i.val (x i) (finrank ℂ (maxGenEigenspace M.toLinearMap i.val)+1) = 0 := by
  apply chain_end (d := finrank ℂ (maxGenEigenspace M.toLinearMap i.val)) _ (Nat.le_succ _)
  unfold chain
  rw [depth (h.cut.finite_root i.property.2) (hx i)]
  exact smul_zero _

variable [Fintype (AtLeastOne M)]

def total (x : Parts M) := realPart (∑ i, x i)

def normalize (x : Parts M) := ‖x‖⁻¹ • x

structure Frame (x : Parts M) : Prop where
  good : Valid x
  unit : ‖x‖ = 1
  real : embed c (total x) = ∑ i, x i

theorem total_sum (x : Parts M) : total x = ∑ i, realPart (x i) :=
  map_sum (takeReal c) x _

theorem total_limit {y : ℕ → Parts M} (hx : Tendsto y along (𝓝 x)) :
    Tendsto (fun n => total (y n)) along (𝓝 (total x)) :=
  (takeReal c).continuous.continuousAt.tendsto.comp
    (tendsto_finsetSum (f := fun i n => y n i) (a := x) Finset.univ
      (fun i _ => tendsto_pi_nhds.mp hx i))

theorem Frame.nonzero (hx : Frame x) : total x ≠ 0 := by
  intro he
  have hh := hx.real.symm.trans ((congrArg (embed c) he).trans (map_zero _))
  have hz : x = 0 := funext (sum_indep hx.good hh)
  have hv := hx.unit
  simp [hz] at hv

theorem frame_limit (h : Slice A M 1) {y : ℕ → Parts M}
    (hy : ∀ᶠ n in along, Frame (y n)) :
    ∃ x : Parts M, Frame x ∧ Tendsto y along (𝓝 x) := by
  have he (i : AtLeastOne M) : ∃ z ∈ rootSpace .generalized M i.val,
      Tendsto (fun n => y n i) along (𝓝 z) := by
    let V := rootSpace .generalized M i.val
    have hh : FiniteDimensional ℂ V := h.cut.finite_root i.property.2
    have := FiniteDimensional.proper ℂ V
    have hp : ∀ᶠ n in along, ∃ u : V, u.val = y n i ∧ ‖u‖ ≤ 1 :=
      hy.mono fun _ hn => ⟨⟨_,hn.good i⟩,rfl,(norm_le_pi_norm _ i).trans_eq hn.unit⟩
    obtain ⟨u,hu⟩ := along_choice hp
    obtain ⟨z,hz⟩ := bounded_limit (u := u) (hu.mono fun _ hn => hn.2)
    exact ⟨_,z.property,(continuous_subtype_val.continuousAt.tendsto.comp hz).congr'
      (hu.mono fun _ hn => hn.1)⟩
  choose x hx ht using he
  have hl := tendsto_pi_nhds.mpr ht
  refine ⟨x,⟨hx,tendsto_nhds_unique hl.norm
    (tendsto_const_nhds.congr' (hy.mono fun _ hn => hn.unit.symm)),?_⟩,hl⟩
  have hu := (embed c).continuous.continuousAt.tendsto.comp (total_limit hl)
  exact tendsto_nhds_unique hu ((tendsto_finsetSum (f := fun i n => y n i)
    (a := x) Finset.univ fun i _ => ht i).congr' (hy.mono fun _ hn => hn.real.symm))

theorem sum_step {φ : History c} (h : Complexifies A M) (hh : ∑ i, x i = embed c φ)
    (n : ℕ) : ∑ i, step x n i = embed c ((A^n) φ) := by
  unfold step
  rw [← map_sum,hh,(h.pow n).embed_apply]

theorem normalized_frame {φ : History c} (hx : Valid x)
    (hh : ∑ i, x i = embed c φ) (hφ : φ ≠ 0) :
    Frame (normalize x) ∧ total (normalize x) = ‖x‖⁻¹ • φ := by
  have hne : x ≠ 0 := by
    intro hx'
    apply hφ
    apply embed_inj c
    rw [map_zero,← hh,hx']
    simp
  have hs : ∑ i, normalize x i = embed c (‖x‖⁻¹ • φ) := by
    change ∑ i, ‖x‖⁻¹ • x i = _
    rw [← Finset.smul_sum,hh,map_smul]
  have hg : total (normalize x) = ‖x‖⁻¹ • φ := by rw [total,hs,realPart_embed]
  exact ⟨⟨hx.scale _,norm_unit hne,by rw [hg,hs]⟩,hg⟩

end Sp


end CyclicDelay
