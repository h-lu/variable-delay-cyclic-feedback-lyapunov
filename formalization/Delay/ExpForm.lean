module

public import Delay.AtMinusInfinity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Polynomial Asymptotics Bornology
variable {g f : ℂ → ℂ} {a b : ℂ} {p q : Polynomial ℂ} {d : ℝ}

def translates (f : ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun z w => f (z+w))

theorem shifted (f : ℂ → ℂ) (z : ℂ) : (fun w => f (z+w)) ∈ translates f :=
  Submodule.subset_span ⟨z,rfl⟩

/-- The parameter a records the value at zero of the polynomial belonging
to exponent zero. No choice of a representation by individual exponentials is needed. -/
structure ExpForm (f : ℂ → ℂ) (a : ℂ) : Prop where
  finite : (translates f).FG
  entire : Differentiable ℂ f
  asymp : ∃ p : Polynomial ℂ, p.eval 0 = a ∧ FlatAtLeft (fun z => f z - p.eval z)

namespace ExpForm

theorem const (a : ℂ) : ExpForm (fun _ => a) a := by
  refine ⟨(Submodule.fg_span_singleton (R := ℂ) (fun _ : ℂ => a)).of_le
    (Submodule.span_le.mpr ?_),differentiable_const _,C a,eval_C,?_⟩
  · rintro _ ⟨z,rfl⟩; exact Submodule.mem_span_singleton_self _
  simpa only [eval_C,sub_self] using flat_zero

theorem variable_form : ExpForm (fun z => z) 0 := by
  refine ⟨((const 1).finite.sup (Submodule.fg_span_singleton (fun z : ℂ => z))).of_le
    (Submodule.span_le.mpr ?_),differentiable_id, X,eval_X,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact Submodule.mem_sup.mpr ⟨z • (fun _ : ℂ => (1:ℂ)),
      (translates _).smul_mem z (shifted (fun _ => 1) 0),_,Submodule.mem_span_singleton_self _,
      by ext w; simp⟩
  simpa only [eval_X,sub_self] using flat_zero

theorem exp (hd : 0 ≤ d) :
    ExpForm (fun z => Complex.exp (z*d)) (if d = 0 then 1 else 0) := by
  rcases hd.eq_or_lt with h|h
  · subst d;simpa using const 1
  rw [ite_eq_right h.ne']
  refine ⟨(Submodule.fg_span_singleton (R := ℂ) (fun z : ℂ => Complex.exp (z*d))).of_le
    (Submodule.span_le.mpr ?_),by fun_prop,0,eval_zero,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨Complex.exp (z*d),by
      funext t;simp only [Pi.smul_apply,smul_eq_mul,add_mul,Complex.exp_add]⟩
  simpa only [eval_zero,sub_zero] using FlatAtLeft.exp h

theorem add (h : ExpForm f a) (k : ExpForm g b) :
    ExpForm (fun z => f z + g z) (a+b) := by
  obtain ⟨p,hp,he⟩ := h.asymp
  obtain ⟨q,hq,hg⟩ := k.asymp
  refine ⟨(h.finite.sup k.finite).of_le (Submodule.span_le.mpr ?_),
    h.entire.add k.entire,p+q,by rw [eval_add,hp,hq],?_⟩
  · rintro _ ⟨z,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,shifted f z,_,shifted g z,rfl⟩
  simpa only [eval_add,add_sub_add_comm] using he.add hg

theorem mul (h : ExpForm f a) (k : ExpForm g b) :
    ExpForm (fun z => f z * g z) (a*b) := by
  obtain ⟨p,hp,he⟩ := h.asymp
  obtain ⟨q,hq,hg⟩ := k.asymp
  refine ⟨(h.finite.mul k.finite).of_le (Submodule.span_le.mpr ?_),
    h.entire.mul k.entire,p*q,by rw [eval_mul,hp,hq],?_⟩
  · rintro _ ⟨z,rfl⟩
    exact Submodule.mul_mem_mul (shifted f z) (shifted g z)
  have hr := ((he.mul hg).add (he.poly q)).add (hg.poly p)
  convert hr using 1
  funext z
  rw [eval_mul]
  ring

theorem sub (h : ExpForm f a) (k : ExpForm g b) :
    ExpForm (fun z => f z - g z) (a-b) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((const (-1)).mul k)

end ExpForm
end Auto

end CyclicDelay
