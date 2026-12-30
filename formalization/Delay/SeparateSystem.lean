module

public import Delay.BalancedPhase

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
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

open scoped Real
open Complex (I)
variable {δ x y : ℝ}

variable {u v : ℂ} {κ g t R : ℝ} {Y H : ℕ → ℝ} {U V : ℕ → ℂ}

variable {θ φ : ℂ} {Z W : ℕ → ℂ} {G : ℕ → ℝ}

namespace Separated
variable {S P S' P' : ℂ} {a b Q : ℝ}

abbrev Params := ℝ × ℂ × ℂ

def offset (p : PairVars) := p.1 + (p.2.1:ℂ)*I

def system (l : ℕ) (d : ℝ) (S P S' P' : ℂ) (p : PairVars × Params) :=
  let u := p.1.1
  let w := offset p.1
  let k := (p.1.2.2:ℂ)
  let e := (p.2.1:ℂ)
  (residual l d S (k*P) (p.2.2.1+e*u) u,
   residual l d S' (k*P') (p.2.2.2+e*w) w)

theorem smooth (l : ℕ) (d : ℝ) (S P S' P' : ℂ) :
    ContDiff ℝ 1 (system l d S P S' P') := by
  unfold system residual offset
  dsimp
  fun_prop

theorem regular (h : Balance l d κ 1 u S P a) (k : Balance l d κ Q u S' P' b)
    (hk : 0 < κ) (hr : velocity d a < velocity d b) :
    Regular (system l d S P S' P') (u,0,κ) (0,I,Q*I) := by
  intro f v hf hv hz
  have h₁ := derivative_left hv
  have h₂ := derivative_left (derivative_right hv)
  have h₃ := derivative_right (derivative_right hv)
  have hu : HasDerivAt (fun t => offset (f t)) (v.1 + (v.2.1:ℂ)*I) 0 :=
    h₁.add (h₂.ofReal_comp.mul_const _)
  have he := derivative_left hz
  have hw := derivative_right hz
  simp only [system,Complex.ofReal_zero,zero_mul,add_zero,Prod.fst_zero] at he
  simp only [system,Complex.ofReal_zero,zero_mul,add_zero,Prod.snd_zero] at hw
  have ha := h.deriv hk (by rw [hf]) (by rw [hf]) h₁ h₃ (by simpa only
    [Complex.ofReal_one,one_mul] using he)
  have hb := k.deriv hk (by simp [hf,offset]) (by rw [hf]) hu h₃ hw
  rw [ha] at hb
  have he' := congrArg Complex.re hb
  simp at he'
  have ht := (he'.resolve_left hr.ne).resolve_right hk.ne'
  rw [ht] at ha hb
  simp at ha hb
  exact Prod.ext ha (Prod.ext hb ht)

def params (l : ℕ) (B y t : ℝ) : Params :=
  (y⁻¹,placed l B y y 0/y,placed l B y t 0/y)

theorem solve (h : Balance l d κ 1 u S P a) (k : Balance l d κ Q u S' P' b)
    (hk : 0 < κ) (hr : velocity d a < velocity d b)
    {T : ℕ → ℝ} (hy : Tendsto Y along atTop)
    (ht : Tendsto (fun n => T n/Y n) along (𝓝 Q)) (B : ℝ) :
    ∃ f : ℕ → PairVars, Tendsto f along (𝓝 (u,0,κ)) ∧
      ∀ᶠ n in along, system l d S P S' P' (f n,params l B (Y n) (T n)) = 0 := by
  have hz := placed_lim hy (tendsto_const_nhds (x := (0:ℂ))) (unit_ratio hy) l B
  rw [Complex.ofReal_one,one_mul] at hz
  apply (regular h k hk hr).continue
    (by simp [PairVars,Module.finrank_prod,Complex.finrank_real_complex])
    (smooth _ _ _ _ _ _).contDiffAt
  · simpa only [system,offset,Complex.ofReal_zero,zero_mul,add_zero,Prod.mk_eq_zero,
      Complex.ofReal_one,one_mul] using And.intro h.root k.root
  exact (inv_scale hy).prodMk_nhds
    (hz.prodMk_nhds (placed_lim hy tendsto_const_nhds ht l B))

theorem placed_add (l : ℕ) (B y t : ℝ) (u : ℂ) :
    placed l B y t u/y = placed l B y t 0/y+(y:ℂ)⁻¹*u := by
  unfold placed baseRoot;ring

theorem unpack (hB : 0 < B) (hy : 0 < y)
    (hs : δ*roll y = S) (hp : roll (d*y) = P)
    (hs' : δ*roll t = S') (hp' : roll (d*t) = P') (p : PairVars)
    (he : system l d S P S' P' (p,params l B y t) = 0) :
    sparseDet l d (δ*B) (scaledGain l d B y p.2.2) 0 (placed l B y y p.1) = 0 ∧
    sparseDet l d (δ*B) (scaledGain l d B y p.2.2) 0 (placed l B y t (offset p)) = 0 := by
  rw [placed_zero _ _ _ hB hy,placed_zero _ _ _ hB hy,hs,hp,hs',hp',placed_add,
    placed_add _ _ _ _ (offset p)]
  simpa only [system,params,Complex.ofReal_inv,Prod.mk_eq_zero] using he

end Separated
end Auto

end CyclicDelay
