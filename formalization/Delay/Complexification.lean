module

public import Delay.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

def assemble (φ ψ : History c) : ComplexHistory c :=
  ⟨fun θ i => (φ θ i : ℂ) + (ψ θ i : ℂ) * Complex.I,
    continuous_pi fun i =>
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp φ.continuous)).add
        ((Complex.continuous_ofReal.comp ((continuous_apply i).comp ψ.continuous)).mul
          continuous_const)⟩

@[simp] theorem realPart_assemble (φ ψ : History c) : realPart (assemble φ ψ) = φ := by
  ext θ i
  simp [realPart, assemble]

@[simp] theorem imagPart_assemble (φ ψ : History c) : imagPart (assemble φ ψ) = ψ := by
  ext θ i
  simp [imagPart, assemble]

theorem complexHistory_ext {z w : ComplexHistory c} (hre : realPart z = realPart w)
    (him : imagPart z = imagPart w) : z = w := by
  apply ContinuousMap.ext
  intro θ
  funext i
  exact Complex.ext (congrArg (fun φ : History c => φ θ i) hre)
    (congrArg (fun ψ : History c => ψ θ i) him)

@[simp] theorem assemble_parts (z : ComplexHistory c) : assemble (realPart z) (imagPart z) = z :=
  complexHistory_ext (realPart_assemble _ _) (imagPart_assemble _ _)

theorem norm_realPart (z : ComplexHistory c) : ‖realPart z‖ ≤ ‖z‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro θ
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (Complex.abs_re_le_norm _).trans
    ((norm_le_pi_norm (z θ) i).trans (z.norm_coe_le_norm _))

theorem norm_imagPart (z : ComplexHistory c) : ‖imagPart z‖ ≤ ‖z‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro θ
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (Complex.abs_im_le_norm _).trans
    ((norm_le_pi_norm (z θ) i).trans (z.norm_coe_le_norm _))

theorem norm_le_parts (z : ComplexHistory c) : ‖z‖ ≤ ‖realPart z‖ + ‖imagPart z‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (norm_coord_le (realPart z) θ i) (norm_coord_le (imagPart z) θ i))

@[simp] theorem realPart_add (z w : ComplexHistory c) :
    realPart (z+w) = realPart z + realPart w := rfl

@[simp] theorem imagPart_add (z w : ComplexHistory c) :
    imagPart (z+w) = imagPart z + imagPart w := rfl

theorem realPart_smul (a : ℂ) (z : ComplexHistory c) :
    realPart (a • z) = a.re • realPart z - a.im • imagPart z := by
  ext θ i
  exact Complex.mul_re _ _

theorem imagPart_smul (a : ℂ) (z : ComplexHistory c) :
    imagPart (a • z) = a.re • imagPart z + a.im • realPart z := by
  ext θ i
  exact Complex.mul_im _ _

def complexExtensionₗ (A : History c →L[ℝ] History c) :
    ComplexHistory c →ₗ[ℂ] ComplexHistory c where
  toFun z := assemble (A (realPart z)) (A (imagPart z))
  map_add' z w := by apply complexHistory_ext <;> simp
  map_smul' a z := by
    apply complexHistory_ext <;> simp [realPart_smul, imagPart_smul]

theorem complexExtension_bound (A : History c →L[ℝ] History c) (z : ComplexHistory c) :
    ‖complexExtensionₗ A z‖ ≤ (2*‖A‖) * ‖z‖ := by
  apply (norm_le_parts _).trans
  change ‖realPart (assemble _ _)‖ + ‖imagPart (assemble _ _)‖ ≤ _
  rw [realPart_assemble, imagPart_assemble, mul_assoc, two_mul]
  exact add_le_add ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_realPart _) (norm_nonneg _))) ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_imagPart _) (norm_nonneg _)))

def complexExtension (A : History c →L[ℝ] History c) : ComplexOperator c :=
  (complexExtensionₗ A).mkContinuous _ (complexExtension_bound A)

theorem complexifies_extension (A : History c →L[ℝ] History c) :
    Complexifies A (complexExtension A) :=
  fun _ => ⟨realPart_assemble _ _, imagPart_assemble _ _⟩

theorem Complexifies.unique {A : History c →L[ℝ] History c} {M N : ComplexOperator c}
    (h : Complexifies A M) (h' : Complexifies A N) : M = N :=
  ContinuousLinearMap.ext fun z =>
    complexHistory_ext ((h z).1.trans (h' z).1.symm) ((h z).2.trans (h' z).2.symm)

theorem Complexifies.comp {A B : History c →L[ℝ] History c} {M N : ComplexOperator c}
    (h : Complexifies A M) (h' : Complexifies B N) : Complexifies (A.comp B) (M.comp N) := by
  intro z
  simp only [ContinuousLinearMap.comp_apply, (h _).1, (h _).2, (h' z).1, (h' z).2,
    and_self]

variable {q : Coeff c} {η : Arguments c} {T : ℝ}

theorem PeriodicData.continuous_read (hp : PeriodicData q η T) (j : Row c) :
    Continuous (η.read j) := by
  have he : η.read j = fun u => u - lag η j u := by
    funext u
    simp [lag]
  rw [he]
  exact continuous_id.sub (hp.2.2 j).1

theorem PeriodicData.measurable (hp : PeriodicData q η T) (j : Row c) :
    AEMeasurable (η.read j) volume :=
  (hp.continuous_read j).aemeasurable

end CyclicDelay
