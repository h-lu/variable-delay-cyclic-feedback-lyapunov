module

public import Delay.Landing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic

variable {p : Parameters} {d : Trial c p} {a z h s t α : ℝ} {x : Curve c}
  {w : Design c p} {δ ρ ν ε : ℝ} {k : ℕ} {η ξ : Arguments c} {φ : History c}

def Trial.shift (d : Trial c p) (h : ℝ) : Trial c p where
  η := d.η.shift h
  q := d.q.shift h
  ξ := d.ξ.shift h
  E t := d.E (t+h)
  u := shiftSignal d.u h
  ν := d.ν
  reg := d.reg.shift h
  budget := d.budget
  bounds := d.bounds.shift h
  actual := d.actual.shift h
  reverse i t := by
    change (∫ v in (d.η.shift h).read i t..t, backCoeff d.q i (v+h)) ≤ d.ν
    rw [intervalIntegral.integral_comp_add_right (backCoeff d.q i)]
    change (∫ v in d.η.read i (t+h)-h+h..t+h, backCoeff d.q i v) ≤ d.ν
    rw [sub_add_cancel]
    exact d.reverse i _
  errors := d.errors.shift h
  errint t := by
    rw [intervalIntegral.integral_comp_add_right d.E,sub_add_eq_add_sub]
    exact d.errint _
  ctrl i := (d.ctrl i).shift h

theorem Trial.shift_law (d : Trial c p) (h t : ℝ) : (d.shift h).law t = d.law (t+h) := by
  funext φ i
  simp only [shift,law,controlled,rhs_shift,shiftSignal]

theorem Trial.translate (h : ℝ) (hx : Forward d.run x (a+h)) :
    Forward (d.shift h).run (shiftCurve x h) a :=
  fun t ht => (d.shift h).law_bounds.translate h (d.shift_law h) (hx (t+h) (add_le_add_left ht h))

theorem Trial.smul (hx : d.run x a z) (hα : 0 ≤ α) : d.run (α • x) a z := by
  refine ⟨hx.1,fun i => ⟨(hx.2 i).1.const_smul α,?_⟩⟩
  filter_upwards [(hx.2 i).2] with u hu
  rw [segment_smul,law,controlled,(rhs_linear d.q d.ξ).scale,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hα,mul_left_comm _ α,← mul_add]
  exact hu.const_mul α

theorem Trial.go (hx : Forward d.run x s) (hα : 0 ≤ α) :
    Forward (d.shift s).run (α • shiftCurve x s) 0 :=
  fun t ht => Trial.smul (Trial.translate s (a := 0) (by rwa [zero_add]) t ht) hα

theorem Trial.normal (hx : Forward d.run x s) (hh : w.Wide d.η δ k s (segment x s))
    (hne : segment x s ≠ 0) :
    NormalStart w δ k (d.shift s) (‖segment x s‖⁻¹ • shiftCurve x s) := by
  have hp := norm_pos_iff.mpr hne
  refine ⟨Trial.go hx (inv_nonneg.mpr hp.le),?_,?_⟩
  · rw [segment_smul,segment_shift,zero_add,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [segment_smul]
    apply Test.smul _ (inv_ne_zero hp.ne')
    apply (test_shift _ _ _ _ _ _ _).mpr
    rw [zero_add]
    exact hh

theorem observe_smul (η : Arguments c) (t : ℝ) (φ : History c) (α : ℝ) (i : Row c) :
    observe η t (α • φ) i = α • observe η t φ i := rfl

theorem Separated.unscale (hα : α ≠ 0) (he : Separated η ξ ε t (α • φ)) :
    Separated η ξ ε t φ := by
  intro i
  have hh := he i
  rw [observe_smul,observe_smul,norm_smul,norm_smul,norm_smul,mul_left_comm] at hh
  exact ⟨le_of_mul_le_mul_left hh.1 (norm_pos_iff.mpr hα),
    le_of_mul_le_mul_left hh.2 (norm_pos_iff.mpr hα)⟩

theorem Landing.unscale (hα : α ≠ 0) (he : Landing w η ρ ν ε k t (α • φ)) :
    Landing w η ρ ν ε k t φ := by
  constructor
  · intro ψ hψ
    exact (test_scale hα).mp (he.ball (α • ψ) (by
      rw [← smul_sub,norm_smul,norm_smul,mul_left_comm ε]
      exact mul_le_mul_of_nonneg_left hψ (norm_nonneg _)))
  · rcases he.ends with ⟨j,hj,hp,hh⟩|hh
    · exact Or.inl ⟨j,hj,hp,(test_scale hα).mp hh⟩
    · exact Or.inr fun ξ ha => Separated.unscale hα (hh ξ ha)

theorem Landing.unshift (he : Landing w (η.shift h) ρ ν ε k t φ) :
    Landing w η ρ ν ε k (t+h) φ := by
  constructor
  · exact fun ψ hψ => (test_shift_history _ _ _ _ _ _ _).mp (he.ball ψ hψ)
  · rcases he.ends with ⟨j,hj,hp,hh⟩|hh
    · exact Or.inl ⟨j,hj,hp,(test_shift_history _ _ _ _ _ _ _).mp hh⟩
    · right
      intro ξ ha i
      have h' := hh _ (ha.shift h) i
      rwa [observe_shift,observe_shift] at h'

theorem Design.Returns.unshift (hα : α ≠ 0)
    (he : w.Returns (d.shift h) (α • shiftCurve x h) k a) :
    w.Returns d x k (a+h) := by
  obtain ⟨u,hu,hn,ht⟩ := he
  rw [segment_smul,segment_shift] at hn ht
  have hh := (test_shift_history d.η (w.K/2) (cost d) k u h _).mp ((test_scale hα).mp ht)
  exact ⟨u+h,⟨by linarith [hu.1],by linarith [hu.2]⟩,fun h' => hn (by rw [h',smul_zero]),hh⟩

end CyclicDelay
