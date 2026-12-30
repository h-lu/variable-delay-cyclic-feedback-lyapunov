module

public import Delay.ModeFlow
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}


theorem separate_exponents {ι : Type} [Finite ι] {Z : ι → ℂ} (hi : Function.Injective Z) :
    ∃ t : ℝ, 0 < t ∧ Function.Injective (fun i => Complex.exp (Z i*t)) := by
  obtain ⟨B,hB⟩ := (finite_range (fun i => |(Z i).im|)).bddAbove
  let t := Real.pi / (|B|+1)
  have ht : 0 < t := div_pos Real.pi_pos (by positivity)
  have hb (i : ι) : |(Z i*(t:ℂ)).im| < Real.pi := by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_pos ht]
    have hh := (hB (mem_range_self i)).trans (le_abs_self B)
    exact (mul_lt_mul_of_pos_right (hh.trans_lt (lt_add_one _)) ht).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨t,ht,fun i j h => hi (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne') ?_)⟩
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hb i)
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (hb j)
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi h₁ h₂.le h₃ h₄.le h

theorem independent_modes (hq : ConstantCoefficients q)
    (hd : ∀ j, Static (lag η j)) (hu : Represents (Solves (rhs q η)) U)
    {ι : Type} [Finite ι] {Z : ι → ℂ} {F : ι → Row c → ℂ} (hi : Function.Injective Z)
    (hn : ∀ i, F i ≠ 0) (he : ∀ i, Kernel q η (Z i) (F i)) :
    LinearIndependent ℂ (fun i => profile (Z i) (F i)) := by
  obtain ⟨t,ht,hg⟩ := separate_exponents hi
  have : Module.Free ℂ (ComplexHistory c) := Module.Free.of_divisionRing ℂ (ComplexHistory c)
  exact eigenvectors_linearIndependent' (R := ℂ) (M := ComplexHistory c)
    (complexExtension (U t 0)).toLinearMap _ hg _
    (fun i => ⟨mem_eigenspace_iff.mpr ((he i).evolve hq hd hu ht.le),profile_ne _ (hn i)⟩)

theorem fixed_power (hb : BoundedBy q b) (hq : ConstantCoefficients q)
    (hd : ∀ j, Static (lag η j)) (hu : Represents (Solves (rhs q η)) U) (ht : 0 < T) :
    PowerCompact (complexExtension (U T 0)) :=
  (hq.periodic hd T).powerCompact (s := 0) hb hu ht (by rw [zero_add];exact complexifies_extension _)

theorem many_modes (hb : BoundedBy q b) (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hu : Represents (Solves (rhs q η)) U) (ht : 0 < T)
    {ι : Type} [Fintype ι] {Z : ι → ℂ} (hi : Function.Injective Z)
    {a : ℝ} (ha : ∀ i, (Z i).re = a) (hz : ∀ i, Characteristic q η (Z i)) :
    Fintype.card ι ≤ finrank ℂ (Sp.ringSpace (complexExtension (U T 0)) (Real.exp (a*T))) := by
  choose F hn he using fun i => characteristic.mp (hz i)
  let M := complexExtension (U T 0)
  let W := Sp.ringSpace M (Real.exp (a*T))
  have hc : PowerCompact M := fixed_power hb hq hd hu ht
  have := Sp.ring_finite hc (Real.exp_pos (a*T))
  have hm (i : ι) : profile (Z i) (F i) ∈ W := by
    have h := (he i).in_ring (hn i) hq hd hu ht.le
    rw [ha i] at h
    exact h
  let f (i : ι) : W := ⟨_,hm i⟩
  have hh : LinearIndependent ℂ f := LinearIndependent.of_comp W.subtype
    (independent_modes hq hd hu hi hn he)
  exact hh.fintype_card_le_finrank

end Auto

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}


theorem two_modes (hb : BoundedBy q b) (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hu : Represents (Solves (rhs q η)) U) (ht : 0 < T)
    (hz : Characteristic q η z) (hn : z.im ≠ 0) :
    2 ≤ finrank ℂ (Sp.ringSpace (complexExtension (U T 0)) (Real.exp (z.re*T))) := by
  let Z : Fin 2 → ℂ := ![z,conj z]
  have hh : z ≠ conj z := by
    intro he
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h
    exact hn (by linarith)
  have hi : Function.Injective Z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Z,hh,Ne.symm hh]
  simpa using many_modes hb hq hd hu ht hi (a := z.re)
    (by intro i; fin_cases i <;> simp [Z])
    (by intro i; fin_cases i; exact hz; exact reflect_root hz)

theorem three_modes (hb : BoundedBy q b) (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hu : Represents (Solves (rhs q η)) U) (ht : 0 < T) {a : ℝ}
    (hh : RootCluster q η a) :
    3 ≤ finrank ℂ (Sp.ringSpace (complexExtension (U T 0)) (Real.exp (a*T))) := by
  obtain ⟨z,w,hz,hw,h₁,h₂,_,hz',_,hw',hc⟩ := hh
  let Z : Fin 3 → ℂ := ![z,w,conj w]
  have h₃ : (conj w).im < z.im := by rw [Complex.conj_im]; linarith
  have ha : z ≠ w := fun he => h₂.ne (congrArg Complex.im he)
  have hb' : conj w ≠ z := fun he => h₃.ne (congrArg Complex.im he)
  have hc' : conj w ≠ w := fun he => (h₃.trans h₂).ne (congrArg Complex.im he)
  have hi : Function.Injective Z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Z,ha,hb',hc',Ne.symm ha,Ne.symm hb',Ne.symm hc']
  simpa using many_modes hb hq hd hu ht hi (a := a)
    (by intro i; fin_cases i <;> simp [Z,hz,hw])
    (by intro i; fin_cases i; exact hz'; exact hw'; exact hc)

theorem cluster_gaps (hb : BoundedBy q b) (hq : ConstantCoefficients q) (hd : ∀ j, Static (lag η j))
    (hu : Represents (Solves (rhs q η)) U) (ht : 0 < T) {a : ℝ}
    (hh : RootCluster q η a) :
    ∃ M, Complexifies (U T 0) M ∧ ¬ AllGaps M ∧ ∃ p, parity c p ∧ TiedGap M p := by
  have hc := fixed_power hb hq hd hu ht
  obtain ⟨p,hp,hg⟩ := Sp.jump hc (Real.exp_pos _) (three_modes hb hq hd hu ht hh)
  exact ⟨_,complexifies_extension _,Sp.gap_impossible hc hg hp,p,hp,hg⟩

end Auto

end CyclicDelay
