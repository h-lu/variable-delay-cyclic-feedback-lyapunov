module

public import Delay.SingleMinor
public import Delay.ThreeRows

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

def tilt (l : ℕ) : ℝ := if l = 0 then 1 else l

/-- Dimensionless characteristic expression with one gain and one diagonal variation.
For l > 0 the variation has trace zero. -/
def sparseDet (l : ℕ) (d C K τ : ℝ) (z : ℂ) :=
  (z*(z-tilt l*τ) - K*Complex.exp (-z*d)) * (z+τ)^l - C*Complex.exp (-z)

/-- Fixed data for a counterexample. Forward gains are set at their allowed upper bound. -/
structure Design (c : Cycle) where
  b : Bounds
  η : Arguments c
  J : Set (Link c)
  j : Link c
  allowed : j ∈ J
  pos : 0 < totalDelay η

namespace Design
variable (a : Design c)

def D := totalDelay a.η
def d := delay a.η a.j.val/a.D
def B := (a.D*a.b.M)^c.m
def C := c.δ*a.B
def unitGain := a.D*a.D*a.b.M

theorem Mpos : 0 < a.b.M := one_pos.trans_le a.b.hM
theorem Dpos : 0 < a.D := a.pos
theorem Bpos : 0 < a.B := pow_pos (mul_pos a.Dpos a.Mpos) _
theorem unitPos : 0 < a.unitGain := mul_pos (mul_pos a.Dpos a.Dpos) a.Mpos
theorem first_instant (hd : a.d = 1) : delay a.η (first c) = 0 := by
  apply alone_delay (j := a.j.val) ((div_eq_one_iff_eq a.Dpos.ne').mp hd)
  exact fun h => a.j.property (congrArg Fin.val h.symm)

def weight (i : Row c) : ℝ :=
  if i = a.j.val then tilt (c.m-2) else if i = previous a.j.val then 0 else -1

def gain (K p : ℝ) (i : Row c) : ℝ :=
  if i = a.j.val then K else if i ∈ Subtype.val '' a.J then p else 0

theorem gain_at (K p : ℝ) (i : Link c) :
    a.gain K p i.val = if i ∈ a.J then if i = a.j then K else p else 0 := by
  simp only [gain,Subtype.val_injective.eq_iff,Set.mem_image]
  by_cases hi : i = a.j
  · subst i;simp [a.allowed]
  simp [hi]

theorem gain_zero (K p : ℝ) : a.gain K p (first c) = 0 := by
  have hn : first c ∉ Subtype.val '' a.J := by
    rintro ⟨i,_,h⟩;exact i.property (congrArg Fin.val h)
  have hj : first c ≠ a.j.val := fun h => hn ⟨_,a.allowed,h.symm⟩
  simp [gain,hj,hn]

def entry (K p : ℝ) (z : ℂ) (i : Row c) :=
  (a.gain K p i:ℂ)*Complex.exp (-z*(delay a.η i/a.D:ℝ))

def det (K τ p : ℝ) (z : ℂ) :=
  finish (fun i => z-(a.weight i:ℂ)*τ) (a.entry K p z) - a.C*Complex.exp (-z)

theorem sparse (K τ : ℝ) (z : ℂ) :
    a.det K τ 0 z = sparseDet (c.m-2) a.d a.C K τ z := by
  unfold det sparseDet
  congr 1
  apply block_finish (j := a.j)
  · simp [weight,(previous_lt a.j.property).ne]
  · simp [weight]
  · intro i hi hj
    simp [weight,hi,hj]
  · simp [entry,gain,d]
  intro i hi
  simp [entry,gain,hi]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[fun_prop] theorem smooth_cast : ContDiff ℝ 1 Complex.ofReal :=
  Complex.ofRealCLM.contDiff

@[fun_prop] theorem smooth_re : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff

@[fun_prop] theorem smooth_im : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff

theorem smooth {k t r : X → ℝ} {u : X → ℂ}
    (hk : ContDiff ℝ 1 k) (ht : ContDiff ℝ 1 t)
    (hr : ContDiff ℝ 1 r) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun v => a.det (k v) (t v) (r v) (u v)) := by
  unfold det
  refine ContDiff.sub (smooth_finish (A := fun v i => u v-(a.weight i:ℂ)*t v)
    (M := fun v => a.entry (k v) (r v) (u v)) (fun i => ?_) (fun i => ?_)) ?_
  · fun_prop
  · simp only [entry,gain]
    split_ifs <;> fun_prop
  fun_prop

theorem real_det (K τ p x : ℝ) : (a.det K τ p x).im = 0 := by
  let A := fun i => (x:ℂ)-(a.weight i:ℂ)*τ
  let M := a.entry K p x
  have ha (i) : conj (A i) = A i := by simp [A]
  have hm (i) : conj (M i) = M i := by simp [M,entry,← Complex.exp_conj]
  have hh (i : Row c) : conj (conti A M i) = conti A M i := by
    induction i using rows with
    | h₀ => simp [conti_first]
    | h i hi h₁ h₂ => simp [conti_next _ _ hi,stepC,ha,hm,h₁,h₂]
  apply Complex.conj_eq_iff_im.mp
  change conj (finish A M - _) = finish A M - _
  simp only [finish,stepC,map_sub,map_mul,map_neg,← Complex.exp_conj,Complex.conj_ofReal,
    hh,ha,hm]

end Design
end Auto

end CyclicDelay
