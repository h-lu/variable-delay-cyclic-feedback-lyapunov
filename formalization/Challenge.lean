module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Discrete Lyapunov functionals for cyclic feedback with several variable delays

Candidate statements of the five main theorems of Haibo Lu, Delay.pdf,
h-lu/variable-delay-cyclic-feedback-lyapunov at 5f468b499051610e23cf1fc9b404867d8183c9c1.
See STATEMENT-MAP.md for the source ranges and conventions. No proofs of A–E here.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical
set_option autoImplicit false

namespace CyclicDelay

/-- Rows are numbered 0 through N = m - 1. -/
structure Cycle where
  m : ℕ
  hm : 2 ≤ m
  r : ℝ
  hr : 0 < r
  δ : ℝ
  hδ : δ = 1 ∨ δ = -1

abbrev Row (c : Cycle) := Fin c.m
abbrev Link (c : Cycle) := {j : Row c // j.val ≠ 0}
abbrev Window (c : Cycle) := Icc (-c.r) (0 : ℝ)
abbrev History (c : Cycle) := C(Window c, Row c → ℝ)
abbrev Curve (c : Cycle) := C(ℝ, Row c → ℝ)
abbrev Index (c : Cycle) := ℝ → History c → ℕ∞
abbrev Signal (c : Cycle) := Row c → ℝ → ℝ

variable {c : Cycle}

def first (c : Cycle) : Row c := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) c.hm⟩

/-- A clock is indexed by its sender. Sender zero uses clock m of the paper. -/
def sender (i : Row c) : Row c :=
  if h : i.val + 1 < c.m then ⟨i.val + 1, h⟩ else first c

def previous (i : Row c) : Row c := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def rowSign (i : Row c) : ℝ := if i.val + 1 = c.m then c.δ else 1

def parity (c : Cycle) (p : ℕ) : Prop := (-1 : ℝ) ^ p = c.δ

def segment (x : Curve c) (t : ℝ) : History c :=
  ⟨fun θ => x (t + θ.val), x.continuous.comp (continuous_const.add continuous_subtype_val)⟩

/-- The band is pointwise, including the actual arguments at isolated times. -/
structure Arguments (c : Cycle) where
  read : Signal c
  band : ∀ j t, read j t - t ∈ Icc (-c.r) 0

def lag (η : Arguments c) (j : Row c) (t : ℝ) : ℝ := t - η.read j t

def Clocks (η : Arguments c) : Prop :=
  ∀ j, Continuous (η.read j) ∧ StrictMono (η.read j)

def observe (η : Arguments c) (t : ℝ) (φ : History c) (i : Row c) : ℝ × ℝ :=
  (φ ⟨0, neg_nonpos.mpr c.hr.le, le_rfl⟩ i,
   φ ⟨η.read (sender i) t - t, η.band (sender i) t⟩ (sender i))

def Adjacent (η : Arguments c) (t : ℝ) (φ : History c) : Prop :=
  ∃ i, observe η t φ i = 0

structure Bounds where
  M : ℝ
  β : ℝ
  hM : 1 ≤ M
  hβ : 0 < β
  hβM : β ≤ M

structure Coeff (c : Cycle) where
  a : Signal c
  b : Signal c
  back : Link c → ℝ → ℝ

/-- Lebesgue measurability, allowing changes on null sets. -/
def InRange (f : ℝ → ℝ) (l h : ℝ) : Prop :=
  AEMeasurable f volume ∧ ∀ᵐ t, f t ∈ Icc l h

def BoundedBy (q : Coeff c) (b : Bounds) : Prop :=
  (∀ i, InRange (q.a i) (-b.M) b.M ∧ InRange (q.b i) b.β b.M) ∧
  ∀ j, InRange (q.back j) 0 b.M

def Supported (J : Set (Link c)) (q : Coeff c) : Prop :=
  ∀ j, j ∉ J → ∀ᵐ t, q.back j t = 0

def reverseTerm (q : Coeff c) (t : ℝ) (v : Row c → ℝ) (i : Row c) : ℝ :=
  if h : i.val = 0 then 0 else q.back ⟨i, h⟩ t * v (previous i)

abbrev Law (c : Cycle) := ℝ → History c → Row c → ℝ
abbrev Evolution (c : Cycle) := Curve c → ℝ → ℝ → Prop

/-- Equation (lin), including the single delayed evaluation of component zero. -/
def rhs (q : Coeff c) (ξ : Arguments c) : Law c := fun t φ i =>
  let v := φ ⟨0, neg_nonpos.mpr c.hr.le, le_rfl⟩
  q.a i t * v i + reverseTerm q t v i + rowSign i * q.b i t * (observe ξ t φ i).2

/-- Only the evolution interval carries the AC and derivative requirements.
A total continuous curve records the history and can be extended constantly outside [s-r,t]. -/
def Solves (f : Law c) : Evolution c := fun x s t =>
  s ≤ t ∧ ∀ i, AbsolutelyContinuousOnInterval (fun u => x u i) s t ∧
    ∀ᵐ u ∂volume.restrict (Icc s t), HasDerivAt (fun v => x v i) (f u (segment x u) i) u

def Entire (S : Evolution c) (x : Curve c) : Prop := ∀ s t, s ≤ t → S x s t
def Forward (S : Evolution c) (x : Curve c) (s : ℝ) : Prop := ∀ t, s ≤ t → S x s t

/-- Existence from every continuous history, with uniqueness on every common interval. -/
def WellPosed (S : Evolution c) : Prop :=
  ∀ s φ, ∃ x, segment x s = φ ∧ Forward S x s ∧
    ∀ y t, segment y s = φ → S y s t → segment y t = segment x t

def BackwardBounded (x : Curve c) : Prop := ∃ K : ℝ, ∀ s ≤ (0 : ℝ), ‖x s‖ ≤ K

def Nonincrease (S : Evolution c) (V : Index c) : Prop :=
  ∀ x s t, S x s t → V t (segment x t) ≤ V s (segment x s)

def PastFinite (S : Evolution c) (V : Index c) : Prop :=
  ∀ x, Entire S x → BackwardBounded x → ∀ t, V t (segment x t) < ⊤

def Drop (S : Evolution c) (η : Arguments c) (V : Index c) (D : ℝ) : Prop :=
  ∀ x t, S x (t - D) t → segment x t ≠ 0 → V t (segment x t) < ⊤ →
    Adjacent η t (segment x t) → V t (segment x t) < V (t - D) (segment x (t - D))

/-- (V1)–(V3) alone. Infinity at a starting history is permitted. -/
def Basic (S : Evolution c) (η : Arguments c) (V : Index c) : Prop :=
  Nonincrease S V ∧ PastFinite S V ∧ ∃ D : ℝ, 0 < D ∧ Drop S η V D

/-! ## A. Prescribed clocks and reverse links -/

def GraphCondition (η : Arguments c) (J : Set (Link c)) : Prop :=
  ∀ j ∈ J, if c.m = 2 ∧ c.δ = 1 then ∀ t, lag η j.val t * lag η (first c) t = 0
    else ∀ t, lag η j.val t = 0

def ZeroOrPositive (η : Arguments c) : Prop :=
  ∀ j, (∀ t, lag η j t = 0) ∨ ∃ a : ℝ, 0 < a ∧ ∀ t, a ≤ lag η j t

def Recurrent (η : Arguments c) : Prop :=
  ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
    TendstoLocallyUniformly (fun n t j => lag η j (t + s n)) (fun t j => lag η j t) atTop

def OfPattern (J : Set (Link c)) (q : Coeff c) : Prop :=
  Supported J q ∧ ∃ b, BoundedBy q b

def Universal (η : Arguments c) (J : Set (Link c)) : Prop :=
  ∀ q, OfPattern J q → ∃ V, Basic (Solves (rhs q η)) η V

def LateZeros (η : Arguments c) (x : Curve c) : Prop :=
  ∀ L : ℝ, ∃ t ≥ L, segment x t ≠ 0 ∧ Adjacent η t (segment x t)

def GraphFailure (η : Arguments c) (J : Set (Link c)) : Prop :=
  ∃ q, OfPattern J q ∧ (∀ i, Continuous (q.a i) ∧ Continuous (q.b i)) ∧
    (∀ j, Continuous (q.back j)) ∧ (∀ j ∈ J, ∃ a : ℝ, 0 < a ∧ ∀ t, a ≤ q.back j t) ∧
    (¬ ∃ V, Basic (Solves (rhs q η)) η V) ∧
    ∃ x, Entire (Solves (rhs q η)) x ∧ (∃ K : ℝ, ∀ t, ‖x t‖ ≤ K) ∧ LateZeros η x

/-- Theorem A (thm:graph). The extra class restriction applies only to necessity and failure. -/
theorem graph (c : Cycle) (η : Arguments c) (hη : Clocks η) (J : Set (Link c)) :
    (∀ q, OfPattern J q → WellPosed (Solves (rhs q η))) ∧
    (GraphCondition η J → Universal η J) ∧
    (ZeroOrPositive η ∨ Recurrent η →
      (Universal η J ↔ GraphCondition η J) ∧ (¬ GraphCondition η J → GraphFailure η J)) := by
  sorry

/-! ## B. A common functional for the full inclusion -/

/-- The band and continuity force surjectivity of each nominal clock. -/
def inverseClock (η : Arguments c) (j : Row c) : ℝ → ℝ := Function.invFun (η.read j)

def HasModulus (ω f : ℝ → ℝ) : Prop := ∀ s t, |f s - f t| ≤ ω |s - t|

def IdentityClocks (η : Arguments c) : Prop := ∀ j t, η.read j t = t

/-- Apply clocks 1, …, m in this order, starting at t. -/
def circuit (η : Arguments c) (t : ℝ) : ℝ :=
  Fin.foldl c.m (fun v i => η.read (sender i) v) t

structure Parameters where
  bounds : Bounds
  a : ℝ
  ha : 0 < a
  ω : ℝ → ℝ
  modulus : ω 0 = 0 ∧ MonotoneOn ω (Ici 0) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0)
  rate : ℝ
  rate_pos : 0 < rate
  target : ℕ

structure Data (c : Cycle) where
  η : Arguments c
  ν : ℝ
  cover : Link c → ℝ → ℝ
  error : ℝ → ℝ

def Admissible (p : Parameters) (ν₀ : ℝ) (d : Data c) : Prop :=
  Clocks d.η ∧ (∀ j, HasModulus p.ω (d.η.read j) ∧ HasModulus p.ω (inverseClock d.η j)) ∧
  (IdentityClocks d.η ∨ ∀ t, p.a ≤ t - circuit d.η t) ∧ 0 < d.ν ∧ d.ν ≤ ν₀ ∧
  (∀ j, InRange (d.cover j) 0 p.bounds.M ∧
    ∀ t, (∫ v in d.η.read j.val t..t, d.cover j v) ≤ d.ν) ∧
  InRange d.error 0 p.bounds.M ∧ ∀ t, (∫ v in t - c.r..t, d.error v) ≤ d.ν

def Actual (η ξ : Arguments c) (ν : ℝ) : Prop :=
  ∀ j, AEMeasurable (ξ.read j) volume ∧ ∀ t, |ξ.read j t - η.read j t| ≤ ν

def Permitted (p : Parameters) (d : Data c) (q : Coeff c) (ξ : Arguments c) : Prop :=
  BoundedBy q p.bounds ∧ (∀ j, ∀ᵐ t, q.back j t ≤ d.cover j t) ∧ Actual d.η ξ d.ν

def MeasurableSignal (e : Signal c) : Prop := ∀ i, AEMeasurable (e i) volume

/-- The arbitrary error e is bounded only along the particular trajectory. -/
def Inclusion (q : Coeff c) (ξ : Arguments c) (E : ℝ → ℝ) (e : Signal c) : Evolution c :=
  fun x s t => Solves (fun u φ i => rhs q ξ u φ i + e i u) x s t ∧
    ∀ i, ∀ᵐ u ∂volume.restrict (Icc s t), |e i u| ≤ E u * ‖segment x u‖

/-- IVP assertion for every normalized error control in (controls). -/
def ControlIVP (q : Coeff c) (ξ : Arguments c) (E : ℝ → ℝ) : Prop :=
  ∀ u : Signal c, (∀ i, InRange (u i) (-1) 1) →
    WellPosed (Solves (fun t φ i => rhs q ξ t φ i + u i t * E t * ‖φ‖))

def ClosedSublevels (V : Index c) : Prop :=
  ∀ p : ℕ, IsClosed {z : ℝ × History c | V z.1 z.2 ≤ (p : ℕ∞)}

def Conic (V : Index c) : Prop :=
  ∀ (p : ℕ) t φ, V t φ ≤ (p : ℕ∞) → ∀ α : ℝ, V t (α • φ) ≤ (p : ℕ∞)

def Homogeneous (V : Index c) : Prop :=
  ∀ t φ (α : ℝ), α ≠ 0 → V t (α • φ) = V t φ

def Static {X : Type} (f : ℝ → X) : Prop := ∀ s t, f s = f t

def Symmetries (d : Data c) (V : Index c) : Prop :=
  (((∀ j, Static (lag d.η j)) ∧ (∀ j, Static (d.cover j)) ∧ Static d.error) → Static V) ∧
  ∀ T : ℝ, 0 < T → (∀ j, Function.Periodic (lag d.η j) T) →
    (∀ j, Function.Periodic (d.cover j) T) → Function.Periodic d.error T → Function.Periodic V T

def WeightedFinite (S : Evolution c) (V : Index c) (rate : ℝ) : Prop :=
  ∀ x, Entire S x → (∃ K : ℝ, ∀ s ≤ (0 : ℝ), Real.exp (rate * s) * ‖x s‖ ≤ K) →
    ∀ t, V t (segment x t) < ⊤

def PositiveGain (g : ℝ → ℝ) : Prop := ∀ B : ℝ, 0 < B → 0 < g B

def LowerBound (S : Evolution c) (V : Index c) (g : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ x s h, h ∈ Icc 0 B → S x s (s + h) → V s (segment x s) < ⊤ →
    g B * ‖segment x s‖ ≤ ‖segment x (s + h)‖

def LocallyConstantAt (V : Index c) (t : ℝ) (φ : History c) : Prop :=
  ∀ᶠ z in 𝓝 (t, φ), V z.1 z.2 = V t φ

def Plateau (S : Evolution c) (V : Index c) (D : ℝ) (x : Curve c) (t : ℝ) : Prop :=
  S x (t - D) t ∧ segment x t ≠ 0 ∧ V (t - D) (segment x (t - D)) = V t (segment x t) ∧
    V t (segment x t) < ⊤

def Separated (η ξ : Arguments c) (γ t : ℝ) (φ : History c) : Prop :=
  ∀ i, γ * ‖φ‖ ≤ ‖observe η t φ i‖ ∧ γ * ‖φ‖ ≤ ‖observe ξ t φ i‖

def Endpoints (S : Evolution c) (V : Index c) (η ξ : Arguments c) (D γ : ℝ) : Prop :=
  ∀ x t, Plateau S V D x t →
    LocallyConstantAt V t (segment x t) ∧ Separated η ξ γ t (segment x t)

structure Constants where
  ν₀ : ℝ
  D : ℝ
  P : ℕ
  γ : ℝ
  gain : ℝ → ℝ

def Uniform (c : Cycle) (p : Parameters) (k : Constants) : Prop :=
  0 < k.ν₀ ∧ 0 < k.D ∧ parity c k.P ∧ p.target ≤ k.P ∧ 0 < k.γ ∧ PositiveGain k.gain

def Common (p : Parameters) (k : Constants) (d : Data c) (V : Index c) : Prop :=
  (∀ t φ, V t φ < ⊤ → ∃ n ≤ k.P, parity c n ∧ V t φ = (n : ℕ∞)) ∧
  ClosedSublevels V ∧ Conic V ∧ Symmetries d V ∧
  ∀ q ξ, Permitted p d q ξ → ControlIVP q ξ d.error ∧
    ∀ e, MeasurableSignal e →
      let S := Inclusion q ξ d.error e
      Nonincrease S V ∧ WeightedFinite S V p.rate ∧ LowerBound S V k.gain ∧
        Endpoints S V d.η ξ k.D k.γ

/-- Theorem B (thm:robust). The uniform constants precede the data and the index
precedes every choice of coefficients, actual arguments, errors, times and histories. -/
theorem robust (c : Cycle) (p : Parameters) :
    ∃ k, Uniform c p k ∧ ∀ d : Data c, Admissible p k.ν₀ d → ∃ V, Common p k d V := by
  sorry

/-! ## C. The rank choices and the linear splitting on the history space -/

abbrev Space (c : Cycle) := Submodule ℝ (History c)
abbrev Planes (c : Cycle) := ℕ → ℝ → Space c
abbrev Operators (c : Cycle) := ℝ → ℝ → History c →L[ℝ] History c
abbrev Feedback (c : Cycle) := Row c → ℝ → History c →L[ℝ] ℝ

def Represents (S : Evolution c) (U : Operators c) : Prop :=
  WellPosed S ∧ ∀ x s t, S x s t → U t s (segment x s) = segment x t

def LinearError (ℓ : Feedback c) (E : ℝ → ℝ) : Prop :=
  ∀ i, (∀ φ, AEMeasurable (fun t => ℓ i t φ) volume) ∧ ∀ᵐ t, ‖ℓ i t‖ ≤ E t

def LinearSolutions (q : Coeff c) (ξ : Arguments c) (ℓ : Feedback c) : Evolution c :=
  Solves (fun t φ i => rhs q ξ t φ i + ℓ i t φ)

def Level (c : Cycle) (P n : ℕ) : Prop := parity c n ∧ n ≤ P

def rankAt (η : Arguments c) (n : ℕ) : ℕ :=
  if IdentityClocks η then min (n + 1) c.m else n + 1

def Dim (X : Space c) (n : ℕ) : Prop :=
  FiniteDimensional ℝ X ∧ Module.finrank ℝ X = n

def Inside (V : Index c) (n : ℕ) (t : ℝ) (φ : History c) : Prop := V t φ ≤ (n : ℕ∞)

def Avoids (V : Index c) (n : ℕ) (t : ℝ) (φ : History c) : Prop :=
  ¬ (φ ≠ 0 ∧ Inside V n t φ)

/-- (moments). Clamping extends the integrand outside [0,1]. The weight is one for n = 0. -/
def moments (η : Arguments c) (p : ℕ) (t : ℝ) (φ : History c) : Fin (rankAt η p) → ℝ :=
  fun n => ∑ i : Row c, ∫ z in (0 : ℝ)..1,
    (i.val + z) ^ n.val * φ (projIcc (-c.r) 0 (neg_nonpos.mpr c.hr.le)
      (-(1 - z) * lag η i t)) i

structure RankBounds where
  b : ℝ
  κ : ℝ
  fast : ℝ
  positive : 0 < b ∧ 0 < κ ∧ 0 < fast

def MomentPlanes (k : Constants) (w : RankBounds) (η : Arguments c) (V : Index c) : Prop :=
  ∃ Y : Planes c, ∀ n, Level c k.P n → ∀ t,
    Dim (Y n t) (rankAt η n) ∧ (∀ φ ∈ Y n t, Inside V n t φ) ∧
    (∀ j, Level c k.P j → j ≤ n → Y j t ≤ Y n t) ∧
    (∀ X : Space c, (∀ φ ∈ X, Inside V n t φ) →
      FiniteDimensional ℝ X ∧ Module.finrank ℝ X ≤ rankAt η n) ∧
    ∀ φ, Inside V n t φ → w.b * ‖φ‖ ≤ ‖moments η n t φ‖

def Fast (rate C s t : ℝ) (φ ψ : History c) : Prop :=
  ‖ψ‖ ≤ C * Real.exp (-(rate + 1) * (t - s)) * ‖φ‖

/-- Exactly the extra choices used from Proposition (rank), including arbitrary continuations. -/
def Ranked (p : Parameters) (k : Constants) (w : RankBounds) (d : Data c) (V : Index c) : Prop :=
  Common p k d V ∧ MomentPlanes k w d.η V ∧
  ∀ q ξ, Permitted p d q ξ → ∀ e, MeasurableSignal e →
    let S := Inclusion q ξ d.error e
    (∀ n, Level c k.P n → ∀ x s t, S x s t → s + k.D ≤ t → segment x s ≠ 0 →
      Inside V n s (segment x s) →
      ∀ ψ, ‖ψ - segment x t‖ ≤ w.κ * ‖segment x t‖ → Inside V n t ψ) ∧
    ∀ x s, Forward S x s → (∀ v ≥ s, Avoids V k.P v (segment x v)) →
      ∀ t ≥ s, Fast p.rate w.fast s t (segment x s) (segment x t)

def RankChoices (c : Cycle) (p : Parameters) (k : Constants) (w : RankBounds) : Prop :=
  Uniform c p k ∧ ∀ d : Data c, Admissible p k.ν₀ d → ∃ V, Ranked p k w d V

/-- The two summand estimates are the two projection bounds. -/
def Complement (X Y : Space c) (L : ℝ) : Prop :=
  IsClosed (X : Set (History c)) ∧ IsClosed (Y : Set (History c)) ∧ IsCompl X Y ∧
  ∀ x ∈ X, ∀ y ∈ Y, ‖x‖ ≤ L * ‖x + y‖ ∧ ‖y‖ ≤ L * ‖x + y‖

def Intrinsic (S : Evolution c) (U : Operators c) (V : Index c) (n : ℕ) (s : ℝ)
    (X Y : Space c) : Prop :=
  (∀ φ, φ ∈ X ↔ ∃ x, Entire S x ∧ segment x s = φ ∧ ∀ v, Inside V n v (segment x v)) ∧
  (∀ φ, φ ∈ Y ↔ ∀ v ≥ s, Avoids V n v (U v s φ))

def Transport (U : Operators c) (E F : Planes c) (n : ℕ) (s t L α : ℝ) : Prop :=
  (U t s) '' (E n s : Set (History c)) = (E n t : Set (History c)) ∧
  MapsTo (U t s) (F n s) (F n t) ∧
  ∀ x ∈ E n s, x ≠ 0 → U t s x ≠ 0 ∧
    ∀ y ∈ F n s, ‖U t s y‖ / ‖U t s x‖ ≤ L * Real.exp (-α * (t - s)) * (‖y‖ / ‖x‖)

def block (E F : Planes c) (n : ℕ) (s : ℝ) : Space c :=
  E n s ⊓ (if n < 2 then ⊤ else F (n - 2) s)

def rankStep (η : Arguments c) (n : ℕ) : ℕ :=
  rankAt η n - (if n < 2 then 0 else rankAt η (n - 2))

def Blocks (U : Operators c) (E F : Planes c) (V : Index c)
    (η ξ : Arguments c) (γ : ℝ) (n : ℕ) (s : ℝ) : Prop :=
  let B := fun j : {j : ℕ // Level c n j} => block E F j.val s
  Dim (block E F n s) (rankStep η n) ∧ rankStep η n ≤ 2 ∧
  iSupIndep B ∧ E n s = ⨆ j, B j ∧
  (∀ t ≥ s, BijOn (U t s) (block E F n s) (block E F n t)) ∧
  ∀ φ ∈ block E F n s, φ ≠ 0 → V s φ = (n : ℕ∞) ∧ Separated η ξ γ s φ

def Splits (p : Parameters) (k : Constants) (w : RankBounds) (d : Data c) (V : Index c)
    (S : Evolution c) (ξ : Arguments c) (L α : ℝ) : Prop :=
  ∃ (U : Operators c) (E F : Planes c), Represents S U ∧
    (∀ s t, s ≤ t → ∀ y ∈ F k.P s, Fast p.rate w.fast s t y (U t s y)) ∧
    ∀ n, Level c k.P n → ∀ s,
      Complement (E n s) (F n s) L ∧ Dim (E n s) (rankAt d.η n) ∧
      (∀ j, Level c k.P j → j ≤ n → E j s ≤ E n s ∧ F n s ≤ F j s) ∧
      Intrinsic S U V n s (E n s) (F n s) ∧ (∀ t ≥ s, Transport U E F n s t L α) ∧
      Blocks U E F V d.η ξ k.γ n s

/-- Theorem C (thm:splitting). Both availability of the rank choices and the assertion
for every such choice are obligations. The estimates are uniform over linear equations. -/
theorem splitting (c : Cycle) (p : Parameters) :
    (∃ k w, RankChoices c p k w) ∧
    ∀ k w, RankChoices c p k w → ∃ L α : ℝ, 0 < L ∧ 0 < α ∧
      ∀ d : Data c, Admissible p k.ν₀ d → ∀ V, Ranked p k w d V →
      ∀ q ξ, Permitted p d q ξ → ∀ ℓ, LinearError ℓ d.error →
        Splits p k w d V (LinearSolutions q ξ ℓ) ξ L α := by
  sorry

/-! ## D. Periodic equations without a clock monotonicity hypothesis -/

abbrev ComplexHistory (c : Cycle) := C(Window c, Row c → ℂ)
abbrev ComplexOperator (c : Cycle) := ComplexHistory c →L[ℂ] ComplexHistory c

def realPart (z : ComplexHistory c) : History c :=
  ⟨fun θ i => (z θ i).re, continuous_pi fun i =>
    Complex.continuous_re.comp ((continuous_apply i).comp z.continuous)⟩

def imagPart (z : ComplexHistory c) : History c :=
  ⟨fun θ i => (z θ i).im, continuous_pi fun i =>
    Complex.continuous_im.comp ((continuous_apply i).comp z.continuous)⟩

def Complexifies (A : History c →L[ℝ] History c) (M : ComplexOperator c) : Prop :=
  ∀ z, realPart (M z) = A (realPart z) ∧ imagPart (M z) = A (imagPart z)

def PeriodicData (q : Coeff c) (η : Arguments c) (T : ℝ) : Prop :=
  (∀ i, Function.Periodic (q.a i) T ∧ Function.Periodic (q.b i) T) ∧
  (∀ j, Function.Periodic (q.back j) T) ∧
  ∀ j, Continuous (lag η j) ∧ Function.Periodic (lag η j) T

def ConstantCoefficients (q : Coeff c) : Prop :=
  (∀ i, Static (q.a i) ∧ Static (q.b i)) ∧ ∀ j, Static (q.back j)

inductive VectorKind where
  | ordinary
  | generalized

def rootSpace (kind : VectorKind) (M : ComplexOperator c) (μ : ℂ) :
    Submodule ℂ (ComplexHistory c) :=
  match kind with
  | .ordinary => Module.End.eigenspace M.toLinearMap μ
  | .generalized => Module.End.maxGenEigenspace M.toLinearMap μ

/-- Take one real span over all eigenvalues of the given modulus. -/
def modulusSpace (kind : VectorKind) (M : ComplexOperator c) (ρ : ℝ) : Space c :=
  Submodule.span ℝ {φ | ∃ μ : ℂ, ‖μ‖ = ρ ∧ Module.End.HasEigenvalue M.toLinearMap μ ∧
    ∃ z ∈ rootSpace kind M μ, φ = realPart z ∨ φ = imagPart z}

def SpectralTest (kind : VectorKind) (η : Arguments c) (T : ℝ) (M : ℝ → ComplexOperator c) :
    Prop :=
  ∀ s ∈ Icc 0 T, ∀ ρ : ℝ, 1 ≤ ρ → ∀ i,
    ∀ φ ∈ modulusSpace kind (M s) ρ, observe η s φ i = 0 → φ = 0

def PeriodicIndex (q : Coeff c) (η : Arguments c) (T : ℝ) (V : Index c) : Prop :=
  Function.Periodic V T ∧ Homogeneous V ∧ ClosedSublevels V ∧ Basic (Solves (rhs q η)) η V

def RegularEnds (S : Evolution c) (V : Index c) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ x t, Plateau S V D x t → LocallyConstantAt V t (segment x t)

def ChosenIndex (q : Coeff c) (η : Arguments c) (T : ℝ) (V : Index c) (g : ℝ → ℝ) : Prop :=
  PeriodicIndex q η T V ∧ {n : ℕ | ∃ t φ, V t φ = (n : ℕ∞)}.Finite ∧
  PositiveGain g ∧ LowerBound (Solves (rhs q η)) V g ∧
  (ConstantCoefficients q → (∀ j, Static (lag η j)) → Static V)

def PersistentIndex (q : Coeff c) (η : Arguments c) (T : ℝ) : Prop :=
  ∃ V g, ChosenIndex q η T V g ∧ ∃ ν₀ D γ : ℝ, 0 < ν₀ ∧ 0 < D ∧ 0 < γ ∧
    Endpoints (Solves (rhs q η)) V η η D γ ∧
    ∀ ν ∈ Ioc 0 ν₀, ∀ ξ, Actual η ξ ν → ControlIVP q ξ (fun _ => ν) ∧
      ∀ e, MeasurableSignal e →
        let S := Inclusion q ξ (fun _ => ν) e
        Nonincrease S V ∧ PastFinite S V ∧ Drop S η V D ∧ Drop S ξ V D ∧
          LowerBound S V g ∧ Endpoints S V η ξ D γ

/-- Failure allows any candidate function, including nonperiodic, discontinuous ones. -/
def PeriodicObstruction (q : Coeff c) (η : Arguments c) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (ℓ : Feedback c) (b : ℝ), 0 < n ∧ b ∈ Ioo 0 ε ∧
    (∀ i, Function.Periodic (ℓ i) (n * T)) ∧ LinearError ℓ (fun _ => b) ∧
    WellPosed (LinearSolutions q η ℓ) ∧ ¬ ∃ V, Basic (LinearSolutions q η ℓ) η V

/-- Theorem D (thm:individual). The basic equivalences test the minimal requirements.
The extra bounds and symmetries are conclusions for a choice of witness. -/
theorem individual (c : Cycle) (q : Coeff c) (η : Arguments c) (T : ℝ)
    (hT : 0 < T) (hb : ∃ b, BoundedBy q b) (hp : PeriodicData q η T) :
    ∃ (U : Operators c) (M : ℝ → ComplexOperator c),
      Represents (Solves (rhs q η)) U ∧ (∀ s, Complexifies (U (s + T) s) (M s)) ∧
      ((∃ V, PeriodicIndex q η T V) ↔ SpectralTest .ordinary η T M) ∧
      (SpectralTest .ordinary η T M → ∃ V g, ChosenIndex q η T V g) ∧
      ((∃ V, PeriodicIndex q η T V ∧ RegularEnds (Solves (rhs q η)) V) ↔
        SpectralTest .generalized η T M) ∧
      (SpectralTest .generalized η T M → PersistentIndex q η T) ∧
      (¬ SpectralTest .generalized η T M → PeriodicObstruction q η T) := by
  sorry

/-! ## E. The constant-delay threshold and its failure -/

def totalDelay (η : Arguments c) : ℝ := ∑ j, lag η j 0

def MeanCondition (η : Arguments c) (J : Set (Link c)) : Prop :=
  ∀ j ∈ J,
    let f := lag η j.val 0 / totalDelay η
    f ∈ Icc 0 (1 / (c.m : ℝ)) ∨
      ((c.m = 2 ∨ (c.m = 3 ∧ c.δ = -1)) ∧ f = 1) ∨
      (c.m = 4 ∧ c.δ = -1 ∧ f = 1 / 2)

def ConstantCase (b : Bounds) (J : Set (Link c)) (q : Coeff c) : Prop :=
  ConstantCoefficients q ∧ BoundedBy q b ∧ Supported J q

def Multiplier (M : ComplexOperator c) (z : ℂ) : Prop :=
  z ≠ 0 ∧ Module.End.HasEigenvalue M.toLinearMap z

/-- The list starts at index zero. Use extended cardinality to exclude infinitely many
copies of an eigenvalue of finite algebraic multiplicity. -/
def Listing (M : ComplexOperator c) (μ : ℕ → ℂ) : Prop :=
  Antitone (fun j => ‖μ j‖) ∧ (∀ j, Multiplier M (μ j)) ∧
  ∀ z, Multiplier M z → (∃ j, μ j = z) ∧ FiniteDimensional ℂ (rootSpace .generalized M z) ∧
    {j | μ j = z}.encard = (Module.finrank ℂ (rootSpace .generalized M z) : ℕ∞)

def AllGaps (M : ComplexOperator c) : Prop :=
  {z | Multiplier M z}.Infinite ∧ ∃ μ, Listing M μ ∧
    ∀ p, parity c p → ‖μ (p + 1)‖ < ‖μ p‖

def spectralPart (M : ComplexOperator c) (test : ℝ → Prop) : Submodule ℂ (ComplexHistory c) :=
  ⨆ z : {z : ℂ // Multiplier M z ∧ test ‖z‖}, rootSpace .generalized M z.val

/-- The equal-modulus group covers positions p+1 and p+2 in one-based numbering.
This witnesses a missing gap even without assuming an infinite enumeration. -/
def TiedGap (M : ComplexOperator c) (p : ℕ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧
    let above := spectralPart M (fun r => ρ < r)
    let through := spectralPart M (fun r => ρ ≤ r)
    FiniteDimensional ℂ above ∧ FiniteDimensional ℂ through ∧
      Module.finrank ℂ above ≤ p ∧ p + 2 ≤ Module.finrank ℂ through

def AllMargins (S : Evolution c) (η : Arguments c) (V : Index c) (D : ℝ) : Prop :=
  ∀ p : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ x t, Plateau S V D x t → V t (segment x t) ≤ (p : ℕ∞) →
    b * ‖segment x (t - D)‖ ≤ ‖segment x t‖ ∧
    ∀ i, b * ‖segment x t‖ ≤ ‖observe η t (segment x t) i‖

def FullIndex (q : Coeff c) (η : Arguments c) (V : Index c) : Prop :=
  let S := Solves (rhs q η)
  Static V ∧ Homogeneous V ∧ ClosedSublevels V ∧
  (∀ t φ, ∃ p, parity c p ∧ V t φ = (p : ℕ∞)) ∧ Nonincrease S V ∧
  ∃ D : ℝ, 0 < D ∧ Drop S η V D ∧
    (∀ x t, Plateau S V D x t → LocallyConstantAt V t (segment x t)) ∧ AllMargins S η V D

def MeanSuccess (η : Arguments c) (q : Coeff c) : Prop :=
  ∃ U, Represents (Solves (rhs q η)) U ∧
    (∀ T : ℝ, 0 < T → ∃ M, Complexifies (U T 0) M ∧ AllGaps M) ∧ ∃ V, FullIndex q η V

/-- The row equations for a nonzero characteristic amplitude, also for m = 2
when the two inputs share a sender and both terms contribute. -/
def Characteristic (q : Coeff c) (η : Arguments c) (z : ℂ) : Prop :=
  ∃ w : Row c → ℂ, w ≠ 0 ∧ ∀ i,
    let back := if h : i.val = 0 then 0 else (q.back ⟨i, h⟩ 0 : ℂ) * w (previous i)
    (z - (q.a i 0 : ℂ)) * w i =
      back + (rowSign i : ℂ) * (q.b i 0 : ℂ) * Complex.exp (-z * lag η (sender i) 0) * w (sender i)

open scoped ComplexConjugate in
def RootCluster (q : Coeff c) (η : Arguments c) (a : ℝ) : Prop :=
  ∃ z w : ℂ, z.re = a ∧ w.re = a ∧ 0 ≤ z.im ∧ z.im < w.im ∧
    (0 < lag η (first c) 0 → 0 < z.im) ∧
    Characteristic q η z ∧ Characteristic q η (conj z) ∧
    Characteristic q η w ∧ Characteristic q η (conj w)

def DecayingWitness (q : Coeff c) (η : Arguments c) : Prop :=
  let S := Solves (rhs q η)
  ∃ x, Entire S x ∧ AnalyticOnNhd ℝ (fun t => x t) univ ∧
    (∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ C * Real.exp (-α * t)) ∧
    (∀ t, segment x t ≠ 0) ∧
    (∃ h : ℝ, 0 < h ∧ ∀ n : ℤ, Adjacent η (n * h) (segment x (n * h))) ∧
    ∀ V, Nonincrease S V → (∃ D : ℝ, 0 < D ∧ Drop S η V D) → ∀ t, V t (segment x t) = ⊤

def MeanFailure (η : Arguments c) (q : Coeff c) (a : ℝ) : Prop :=
  (∃ U, Represents (Solves (rhs q η)) U ∧ ∀ T : ℝ, 0 < T →
    ∃ M, Complexifies (U T 0) M ∧ ¬ AllGaps M ∧ ∃ p, parity c p ∧ TiedGap M p) ∧
  (¬ ∃ V, FullIndex q η V) ∧ RootCluster q η a ∧ DecayingWitness q η

/-- Theorem E (thm:mean). One threshold precedes all constant coefficients and time
steps. The failure sequence keeps the delays, coefficient bounds and allowed set fixed. -/
theorem mean (c : Cycle) (b : Bounds) (η : Arguments c) (J : Set (Link c))
    (hd : ∀ j, Static (lag η j)) (hpos : ∃ j, 0 < lag η j 0) :
    (MeanCondition η J → ∃ ε : ℝ, 0 < ε ∧ ∀ q, ConstantCase b J q →
      (∀ j ∈ J, q.back j 0 ≤ ε) → MeanSuccess η q) ∧
    (¬ MeanCondition η J → ∃ (q : ℕ → Coeff c) (a : ℕ → ℝ),
      Tendsto a atTop atBot ∧
      (∀ j ∈ J, (∀ n, 0 < (q n).back j 0) ∧ Tendsto (fun n => (q n).back j 0) atTop (𝓝 0)) ∧
      ∀ n, ConstantCase b J (q n) ∧ MeanFailure η (q n) (a n)) := by
  sorry

end CyclicDelay
