module

public import Delay.GainDesign
public import Delay.FailureSequence

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {b : Bounds} {η : Arguments c} {J : Set (Link c)}
  {j : Link c} {z w : ℂ} {K d B τ p ε : ℝ}

namespace Design
variable (a : Design c)

def coefficients (K τ p : ℝ) : Coeff c where
  a i _ := a.weight i*τ/a.D
  b _ _ := a.b.M
  back i _ := a.gain K p i.val/a.unitGain

theorem scaled_minor (K τ p : ℝ) (z : ℂ) (i : Row c) :
    a.entry K p z i = (a.D:ℂ)*a.D *
      minorDiag (a.coefficients K τ p) a.η (z/a.D) i := by
  have hD := Complex.ofReal_ne_zero.mpr a.Dpos.ne'
  have hM := Complex.ofReal_ne_zero.mpr a.Mpos.ne'
  have hr : reverse (a.coefficients K τ p) i = a.gain K p i / a.unitGain := by
    by_cases hi : i.val = 0
    · rw [show i = first c from Fin.ext hi,zero_reverse,a.gain_zero,zero_div]
    rw [reverse,backCoeff,dite_eq_right hi]
    rfl
  rw [entry,minorDiag,linkGain,hr,show (a.coefficients K τ p).b (previous i) 0 = a.b.M
    from rfl,unitGain]
  push_cast
  rw [show -(z/(a.D:ℂ))*delay a.η i = -z*((delay a.η i:ℂ)/a.D) by ring]
  field_simp

theorem scaled_chi (K τ p : ℝ) (z : ℂ) :
    a.det K τ p z = (a.D:ℂ)^c.m * chi (a.coefficients K τ p) a.η (z/a.D) := by
  have hD := Complex.ofReal_ne_zero.mpr a.Dpos.ne'
  let q := a.coefficients K τ p
  have ha (i) : z-(a.weight i:ℂ)*τ = (a.D:ℂ)*mainDiag q (z/a.D) i := by
    rw [mainDiag,show q.a i 0 = a.weight i*τ/a.D from rfl]
    push_cast
    field_simp
  have hb : sizeB q = a.b.M^c.m := by simp [sizeB,q,coefficients,Row]
  have he := scaled_finish (D := fun _ => (a.D:ℂ)) ha (a.scaled_minor K τ p z)
    (minor_zero q a.η _)
  rw [det,he,chi,mul_sub]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,Row]
  congr 1
  change _ = _ * closing q a.η (z/a.D)
  rw [closing,fullGain,hb,C,B,show -(z/(a.D:ℂ))*totalDelay a.η = -z by
    change -(z/(a.D:ℂ))*a.D = -z
    field_simp]
  push_cast
  rw [mul_pow]
  ring

theorem actual_root (hq : ConstantCase a.b a.J (a.coefficients K τ p))
    (hz : a.det K τ p z = 0) : Characteristic (a.coefficients K τ p) a.η (z/a.D) := by
  rw [a.scaled_chi] at hz
  exact (scalar_root hq).mpr ((mul_eq_zero.mp hz).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr a.Dpos.ne')))

def cap (ε : ℝ) := min ε a.b.M*a.unitGain

theorem cap_pos (he : 0 < ε) : 0 < a.cap ε := mul_pos (lt_min he a.Mpos) a.unitPos

theorem small_back (hK : K ∈ Ioo 0 (a.cap ε)) (hp : p ∈ Ioo 0 (a.cap ε))
    (i : Link c) (hi : i ∈ a.J) :
    a.gain K p i.val/a.unitGain ∈ Ioc 0 (min ε a.b.M) := by
  have h : a.gain K p i.val ∈ Ioo 0 (a.cap ε) := by
    rw [a.gain_at,ite_eq_left hi]
    split <;> assumption
  exact ⟨div_pos h.1 a.unitPos,(div_lt_iff₀ a.unitPos).mpr h.2 |>.le⟩

def small_diag (τ : ℝ) := ∀ i, |a.weight i*τ/a.D| ≤ a.b.M

theorem eventually_diag {t : ℕ → ℝ} (ht : Tendsto t along (𝓝 0)) :
    ∀ᶠ n in along, a.small_diag (t n) := by
  unfold small_diag
  apply eventually_all.mpr
  intro i
  have hh : Tendsto (fun n => |a.weight i*t n/a.D|) along (𝓝 0) := by
    simpa using ((ht.const_mul (a.weight i)).div_const a.D).abs
  exact hh.eventually (ge_mem_nhds a.Mpos)

theorem realised (hK : K ∈ Ioo 0 (a.cap ε)) (hp : p ∈ Ioo 0 (a.cap ε))
    (ht : a.small_diag τ) : ConstantCase a.b a.J (a.coefficients K τ p) ∧
      ∀ i ∈ a.J, (a.coefficients K τ p).back i 0 ∈ Ioc 0 ε := by
  have ha (x l h : ℝ) (hx : x ∈ Icc l h) : InRange (fun _ => x) l h :=
    ⟨aemeasurable_const,Eventually.of_forall fun _ => hx⟩
  have hz (i : Link c) (hi : i ∉ a.J) :
      a.gain K p i.val/a.unitGain = 0 := by rw [a.gain_at,ite_eq_right hi,zero_div]
  refine ⟨⟨⟨fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩,
    ⟨fun i => ⟨ha _ _ _ (abs_le.mp (ht i)),ha _ _ _ ⟨a.b.hβM,le_rfl⟩⟩,fun i =>
      ha _ _ _ ?_⟩,fun i hi => Eventually.of_forall fun _ => hz i hi⟩,fun i hi => ?_⟩
  · by_cases hi : i ∈ a.J
    · have hh := a.small_back hK hp i hi
      exact ⟨hh.1.le,hh.2.trans (min_le_right _ _)⟩
    change a.gain K p i.val/a.unitGain ∈ Icc 0 a.b.M
    rw [hz i hi]
    exact ⟨le_rfl,a.Mpos.le⟩
  have hh := a.small_back hK hp i hi
  exact ⟨hh.1,hh.2.trans (min_le_left _ _)⟩

end Design
end Auto

end CyclicDelay
