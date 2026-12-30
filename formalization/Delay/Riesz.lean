module

public import Delay.PowerCompact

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


theorem pow_apply {A : E →L[ℂ] E} (h : A x = μ • x) (n : ℕ) :
    (A ^ n) x = μ ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,h,map_smul,ih,smul_smul,← pow_succ']

theorem lin_pow {f : Module.End ℂ E} (h : f x = μ • x) (n : ℕ) :
    (f^n) x = μ^n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,h,map_smul,ih,smul_smul,← pow_succ']

theorem eigen (h : A x = μ • x) (hx : x ≠ 0) : HasEigenvalue A.toLinearMap μ :=
  hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr h,hx⟩

theorem comm (h : Commute A B) (x : E) : A (B x) = B (A x) :=
  DFunLike.congr_fun h.eq x

theorem idem (h : IsIdempotentElem P) (x : E) : P (P x) = P x :=
  DFunLike.congr_fun h.eq x

theorem comm_lin (h : Commute A B) : Commute A.toLinearMap B.toLinearMap := by
  show A.toLinearMap * B.toLinearMap = B.toLinearMap * A.toLinearMap
  rw [← ContinuousLinearMap.toLinearMap_mul,h.eq,ContinuousLinearMap.toLinearMap_mul]

/-- Remove a single spectral value by the stable range projection. -/
theorem remove_one (hK : IsCompactOperator K) (hμ : μ ≠ 0) :
    ∃ P : E →L[ℂ] E, IsIdempotentElem P ∧
      (∀ L, Commute L K → Commute P L) ∧ FiniteDimensional ℂ P.range ∧
      ∀ (z : ℂ) (x : E), K x = z • x → P x = if z = μ then x else 0 := by
  obtain ⟨p,P,hp,_,hd⟩ := hK.exists_projection_ker_range_pow_sub_smul hμ
  let f : Module.End ℂ E := K.toLinearMap - μ • 1
  have hr : P.range = LinearMap.ker (f^(p+1)) := (hd _ (Nat.le_succ p)).1
  have hn : P.ker = LinearMap.range (f^(p+1)) := (hd _ (Nat.le_succ p)).2
  refine ⟨P,hp,?_,?_,?_⟩
  · intro L hL
    have hc : Commute L.toLinearMap f :=
      (comm_lin hL).sub_right ((Commute.one_right _).smul_right μ)
    have hh (x : E) : (f^(p+1)) (L x) = L ((f^(p+1)) x) :=
      LinearMap.congr_fun (hc.pow_right (p+1)).eq.symm x
    rw [ContinuousLinearMap.IsIdempotentElem.commute_iff hp,hr,hn]
    constructor
    · intro x hx
      change (f^(p+1)) x = 0 at hx
      change (f^(p+1)) (L x) = 0
      rw [hh,hx,map_zero]
    · rintro _ ⟨x,rfl⟩
      exact ⟨L x,hh x⟩
  · rw [hr]
    have he := hK.finiteDimensional_genEigenspace_nat hμ (p+1)
    rw [genEigenspace_nat] at he
    exact he
  intro z x hx
  have hh : (f^(p+1)) x = (z-μ)^(p+1) • x :=
    lin_pow (show f x = (z-μ) • x by
      change K x - μ • x = _
      rw [hx,sub_smul]) _
  split
  · next he =>
      have hx' : x ∈ P.range := by
        rw [hr,LinearMap.mem_ker,hh,he,sub_self,zero_pow (by omega),zero_smul]
      obtain ⟨y,rfl⟩ := hx'
      exact idem hp y
  · next he =>
      change x ∈ P.ker
      rw [hn,← Submodule.smul_mem_iff _ (pow_ne_zero (p+1) (sub_ne_zero.mpr he))]
      exact ⟨x,hh⟩

theorem remove_set (hK : IsCompactOperator K) {S : Set ℂ} (hs : S.Finite)
    (hz : 0 ∉ S) :
    ∃ Q : E →L[ℂ] E, IsIdempotentElem Q ∧
      (∀ L, Commute L K → Commute Q L) ∧ FiniteDimensional ℂ Q.ker ∧
      ∀ (z : ℂ) (x : E), K x = z • x → Q x = if z ∈ S then 0 else x := by
  induction S,hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨1,one_mul _, fun _ _ => Commute.one_left _,?_,by simp⟩
    apply Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℂ E))
    exact fun _ hx => by simpa using (show _ = (0 : E) from hx)
  | @insert μ S _ _ ih =>
    obtain ⟨Q,hQ,hc,hf,hq⟩ := ih fun h => hz (mem_insert_of_mem _ h)
    obtain ⟨P,hP,hpc,hpf,hp⟩ := remove_one hK (μ := μ) (by rintro rfl; simp at hz)
    have hqp := hc P (hpc K (.refl K))
    refine ⟨Q * (1-P),IsIdempotentElem.mul_of_commute
      ((Commute.one_right Q).sub_right hqp) hQ hP.one_sub,
      fun L hL => (hc L hL).mul_left ((Commute.one_left _).sub_left (hpc L hL)),?_,?_⟩
    · apply Submodule.finiteDimensional_of_le (S₂ := Q.ker ⊔ P.range)
      intro x hx
      exact Submodule.mem_sup.mpr ⟨x-P x,hx,P x,⟨x,rfl⟩,sub_add_cancel _ _⟩
    intro z x hx
    change Q (x-P x) = _
    rw [map_sub,hp z x hx]
    by_cases he : z = μ
    · simp [he]
    simp [he,hq z x hx]

/-- The spectral cut for a power-compact operator, tested first on eigenvectors. -/
structure Cut (A : E →L[ℂ] E) (r : ℝ) (Q : E →L[ℂ] E) : Prop where
  pos : 0 < r
  idem : IsIdempotentElem Q
  commute : Commute Q A
  finite : FiniteDimensional ℂ Q.ker
  test : ∀ (z : ℂ) (x : E), A x = z • x → Q x = if r ≤ ‖z‖ then 0 else x

theorem cut_exists (h : PowerCompact A) (hr : 0 < r) : ∃ Q, Cut A r Q := by
  obtain ⟨n,hn,hk⟩ := h
  have hp := pow_pos hr n
  obtain ⟨Q,hQ,hc,hf,hq⟩ :=
    remove_set hk (hk.finite_eigenvalues_norm_ge hp) (by simp [hp])
  refine ⟨Q,hr,hQ,hc A ((Commute.refl A).pow_right n),hf,?_⟩
  intro z x hx
  by_cases hx' : x = 0
  · simp [hx']
  have he := pow_apply hx n
  rw [hq _ _ he]
  simp only [mem_ofPred_eq,eigen he hx',true_and,norm_pow,
    pow_le_pow_iff_left₀ hr.le (norm_nonneg z) hn.ne']

end Sp


end CyclicDelay
