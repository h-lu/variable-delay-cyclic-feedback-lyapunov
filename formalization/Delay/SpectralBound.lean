module

public import Delay.RootCut

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp

open Module End
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A B K P Q : E →L[ℂ] E} {x y : E} {μ z : ℂ} {a b r : ℝ}


/-- A spectral value of a power-compact operator has the modulus of an eigenvalue
when nonzero. This avoids choosing a particular branch of a complex root. -/
theorem power_eigen [CompleteSpace E] (h : PowerCompact A) (hz : z ∈ spectrum ℂ A)
    (hne : z ≠ 0) : ∃ μ, HasEigenvalue A.toLinearMap μ ∧ ‖μ‖ = ‖z‖ := by
  obtain ⟨n,hn,hk⟩ := h
  have he := (hk.hasEigenvalue_iff_mem_spectrum (pow_ne_zero n hne)).mpr
    (spectrum.pow_mem_pow A n hz)
  let V := eigenspace (A^n).toLinearMap (z^n)
  have hf : FiniteDimensional ℂ V := hk.finiteDimensional_eigenspace (pow_ne_zero n hne)
  have hn' : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr he
  have hi (x : E) (hx : x ∈ V) : A x ∈ V := by
    have hh : (A^n) x = z^n • x := mem_eigenspace_iff.mp hx
    apply mem_eigenspace_iff.mpr
    change (A^n) (A x) = _
    rw [comm ((Commute.refl A).pow_left n),hh,map_smul]
  obtain ⟨μ,hμ⟩ := exists_eigenvalue (A.toLinearMap.restrict hi)
  obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
  have hx' : (x : E) ≠ 0 := fun h' => hx.2 (Subtype.ext h')
  have hxμ : A x = μ • (x : E) := congrArg Subtype.val hx.apply_eq_smul
  refine ⟨μ,eigen hxμ hx',?_⟩
  have heq : μ^n • (x : E) = z^n • (x : E) :=
    (pow_apply hxμ n).symm.trans (mem_eigenspace_iff.mp x.property)
  have hd : μ^n = z^n := smul_left_injective ℂ hx' heq
  apply le_antisymm
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hn.ne',← norm_pow,← norm_pow,hd]
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hn.ne',← norm_pow,← norm_pow,hd]

theorem power_upper [CompleteSpace E] (h : ∀ z ∈ spectrum ℂ A, ‖z‖ < r) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ‖A^n‖ ≤ C*r^n := by
  rcases subsingleton_or_nontrivial E with hs|hs
  · exact ⟨1,le_rfl,fun n => by
      rw [Subsingleton.elim (A^n) 0,norm_zero]
      positivity⟩
  have hl : spectralRadius ℂ A < ENNReal.ofReal r := by
    have he := spectrum.spectralRadius_lt_of_forall_lt A (r := ⟨r,hr.le⟩) h
    exact he.trans_eq (ENNReal.coe_nnreal_eq ⟨r,hr.le⟩)
  have hh := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_lt_const hl
  obtain ⟨N,hN⟩ := (hh.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  obtain ⟨C,hC⟩ := ((finite_Iic N).image (fun n => ‖A^n‖ / r^n)).bddAbove
  refine ⟨max C 1,le_max_right _ _,fun n => ?_⟩
  rcases le_total n N with hn|hn
  · apply (div_le_iff₀ (pow_pos hr n)).mp
    exact le_max_of_le_left (hC (mem_image_of_mem _ hn))
  have hp := (ENNReal.ofReal_lt_ofReal_iff hr).mp (hN n hn).1
  rw [one_div] at hp
  have hb := pow_le_pow_left₀ (by positivity) hp.le n
  rw [Real.rpow_inv_natCast_pow (norm_nonneg _) (hN n hn).2.ne'] at hb
  exact hb.trans (le_mul_of_one_le_left (pow_pos hr n).le (le_max_right _ _))

theorem strict_upper [CompleteSpace E] (h : ∀ z ∈ spectrum ℂ A, ‖z‖ < r) (hr : 0 < r) :
    ∃ a ∈ Ioo 0 r, ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ‖A^n‖ ≤ C*a^n := by
  rcases (spectrum ℂ A).eq_empty_or_nonempty with hs|hs
  · refine ⟨r/2,⟨half_pos hr,half_lt_self hr⟩,power_upper ?_ (half_pos hr)⟩
    simp [hs]
  obtain ⟨z,hz,hm⟩ := (spectrum.isCompact A).exists_isMaxOn hs continuous_norm.continuousOn
  obtain ⟨a,ha,ha'⟩ := exists_between (h z hz)
  have hp := (norm_nonneg z).trans_lt ha
  exact ⟨a,⟨hp,ha'⟩,power_upper (fun _ ht => lt_of_le_of_lt (hm ht) ha) hp⟩

theorem Cut.slow [CompleteSpace E] (h : Cut A r Q) (hc : PowerCompact A) :
    ∃ a ∈ Ioo 0 r, ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (x : E), Q x = x →
      ‖(A^n) x‖ ≤ C*a^n*‖x‖ := by
  have hq : PowerCompact (A*Q) := by
    obtain ⟨n,hn,hk⟩ := hc
    refine ⟨n,hn,?_⟩
    rw [h.commute.symm.mul_pow]
    exact hk.mul_right _
  have hb (z : ℂ) (hz : z ∈ spectrum ℂ (A*Q)) : ‖z‖ < r := by
    by_contra! he
    obtain ⟨w,hw,hwe⟩ := power_eigen hq hz (norm_pos_iff.mp (h.pos.trans_le he))
    obtain ⟨x,hx⟩ := hw.exists_hasEigenvector
    have hne : w ≠ 0 := norm_pos_iff.mp (by rw [hwe]; exact h.pos.trans_le he)
    have hx' : A (Q x) = w • x := hx.apply_eq_smul
    have hf : Q x = x := by
      apply smul_right_injective E hne
      dsimp only
      rw [← map_smul,← hx',comm h.commute,Sp.idem h.idem]
    rw [hf] at hx'
    have hg := h.test w x hx'
    rw [hf,hwe,ite_eq_left he] at hg
    exact hx.2 hg
  obtain ⟨a,ha,C,hC,hh⟩ := strict_upper hb h.pos
  refine ⟨a,ha,C,hC,fun n x hx => ?_⟩
  have he : (A^n) x = ((A*Q)^n) x := by
    rw [h.commute.symm.mul_pow,mul_apply_eq_comp]
    cases n with
    | zero => simp
    | succ n => rw [h.idem.pow_succ_eq,hx]
  rw [he]
  exact (((A*Q)^n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hh n) (norm_nonneg _))

end Sp


end CyclicDelay
