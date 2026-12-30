module

public import Delay.CutTransport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


@[simp] theorem realPart_zero : realPart (0 : ComplexHistory c) = 0 := rfl
@[simp] theorem imagPart_zero : imagPart (0 : ComplexHistory c) = 0 := rfl

@[simp] theorem realPart_rsmul (a : ℝ) (z : ComplexHistory c) :
    realPart (a • z) = a • realPart z := by ext θ i; simp [realPart]
@[simp] theorem imagPart_rsmul (a : ℝ) (z : ComplexHistory c) :
    imagPart (a • z) = a • imagPart z := by ext θ i; simp [imagPart]

def takeReal (c : Cycle) : ComplexHistory c →L[ℝ] History c :=
  LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := ComplexHistory c) (F := History c)
    {toFun := realPart, map_add' := realPart_add, map_smul' := realPart_rsmul}
    1 (fun x => by rw [one_mul]; exact norm_realPart _)

def takeImag (c : Cycle) : ComplexHistory c →L[ℝ] History c :=
  LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := ComplexHistory c) (F := History c)
    {toFun := imagPart, map_add' := imagPart_add, map_smul' := imagPart_rsmul}
    1 (fun x => by rw [one_mul]; exact norm_imagPart _)

theorem norm_assemble_zero (φ : History c) : ‖assemble φ 0‖ = ‖φ‖ := by
  apply le_antisymm
  · simpa using norm_le_parts (assemble φ 0)
  · simpa using norm_realPart (assemble φ 0)

def embed (c : Cycle) : History c →L[ℝ] ComplexHistory c :=
  LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := History c) (F := ComplexHistory c)
    {toFun := fun φ => assemble φ 0,
     map_add' := by intro φ ψ; apply complexHistory_ext <;> simp
     map_smul' := by intro a φ; apply complexHistory_ext <;> simp}
    1 (fun x => by rw [one_mul]; exact (norm_assemble_zero x).le)

@[simp] theorem realPart_embed (φ : History c) : realPart (embed c φ) = φ := realPart_assemble _ _
@[simp] theorem imagPart_embed (φ : History c) : imagPart (embed c φ) = 0 := imagPart_assemble _ _
@[simp] theorem norm_embed (φ : History c) : ‖embed c φ‖ = ‖φ‖ := norm_assemble_zero _

theorem embed_inj (c : Cycle) : Function.Injective (embed c) :=
  Function.LeftInverse.injective realPart_embed

theorem Complexifies.embed_apply {A : History c →L[ℝ] History c} {M : ComplexOperator c}
    (h : Complexifies A M) (φ : History c) : M (embed c φ) = embed c (A φ) := by
  apply complexHistory_ext <;> simp [(h _).1,(h _).2]

def reflectC (z : ComplexHistory c) : ComplexHistory c := assemble (realPart z) (-imagPart z)

@[simp] theorem realPart_reflect (z : ComplexHistory c) :
    realPart (reflectC z) = realPart z := realPart_assemble _ _
@[simp] theorem imagPart_reflect (z : ComplexHistory c) :
    imagPart (reflectC z) = -imagPart z := imagPart_assemble _ _

theorem reflect_sub (z w : ComplexHistory c) :
    reflectC (z-w) = reflectC z-reflectC w := by
  apply complexHistory_ext
  · rw [realPart_reflect]
    change realPart z - realPart w = realPart (reflectC z) - realPart (reflectC w)
    rw [realPart_reflect, realPart_reflect]
  · rw [imagPart_reflect]
    change -(imagPart z - imagPart w) = imagPart (reflectC z) - imagPart (reflectC w)
    rw [imagPart_reflect, imagPart_reflect]
    abel

theorem Complexifies.reflect {A : History c →L[ℝ] History c} {M : ComplexOperator c}
    (h : Complexifies A M) (z : ComplexHistory c) : reflectC (M z) = M (reflectC z) := by
  apply complexHistory_ext <;> simp [(h _).1,(h _).2]


end CyclicDelay
