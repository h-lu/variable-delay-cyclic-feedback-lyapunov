module

public import Delay.AdjacentSystem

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

variable {θ φ : ℂ}

namespace AdjacentSystem

def parameters (l : ℕ) (d B g y : ℝ) : Params :=
  (y⁻¹,depth l B y/y,roll (d*y),roll (d*(y+g)))

def secondOffset (p : PairVars) (y : ℝ) :=
  p.1 + ((y:ℂ)⁻¹*((p.2.1:ℂ)*I))

theorem offset_lim {P : ℕ → PairVars} (hy : Tendsto Y along atTop) {a : PairVars}
    (hp : Tendsto P along (𝓝 a)) :
    Tendsto (fun n => secondOffset (P n) (Y n)) along (𝓝 a.1) := by
  simpa only [secondOffset,Complex.ofReal_inv,Complex.ofReal_zero,zero_mul,add_zero] using
    hp.fst_nhds.add ((inv_scale hy).ofReal.mul (hp.snd_nhds.fst_nhds.ofReal.mul_const I))

theorem phase_lim (d g : ℝ)
    (h : Tendsto (fun n => roll (d*Y n)) along (𝓝 (roll (d*x)))) :
    Tendsto (fun n => roll (d*(Y n+g))) along (𝓝 (roll (d*(x+g)))) := by
  simp only [mul_add,roll_add]
  exact h.mul_const _

theorem solve (l : ℕ) (d B g : ℝ) (hy : Tendsto Y along atTop)
    (hθ : Tendsto (fun n => roll (d*Y n)) along (𝓝 θ))
    (hφ : Tendsto (fun n => roll (d*(Y n+g))) along (𝓝 φ))
    (ha : 0 < (θ-φ).re) (hk : κ = ((l:ℝ)+2)*g/(θ-φ).re) :
    ∃ P : ℕ → PairVars, Tendsto P along (𝓝 (0,κ*(θ-φ).im,κ)) ∧
      ∀ᶠ n in along, divided l d g (P n,parameters l d B g (Y n)) = 0 :=
  (at_limit_reg l d g θ φ ha _ _).continue
    (by simp [PairVars,Module.finrank_prod,Complex.finrank_real_complex])
    (smooth l d g).contDiffAt (at_limit l d g θ φ ha hk)
    ((inv_scale hy).prodMk_nhds ((depth_limit hy l B).prodMk_nhds (hθ.prodMk_nhds hφ)))

theorem unpack (hB : 0 < B) (hy : 0 < y) (hδ : (δ:ℂ)*roll y = -I^l)
    (he : roll (y+g) = roll y) (p : PairVars)
    (hf : divided l d g (p,parameters l d B g y) = 0) :
    sparseDet l d (δ*B) (scaledGain l d B y (p.2.2/y)) 0 (placed l B y y p.1) = 0 ∧
    sparseDet l d (δ*B) (scaledGain l d B y (p.2.2/y)) 0
      (placed l B y (y+g) (secondOffset p y)) = 0 := by
  let r := I+(depth l B y:ℂ)/y+(y:ℂ)⁻¹*p.1
  let v := (p.2.1:ℂ)*I
  let h := (g:ℂ)*I+(y:ℂ)⁻¹*v
  let θ := roll (d*y)
  let φ := roll (d*(y+g))
  let k := (p.2.2:ℂ)
  let e := (y:ℂ)⁻¹
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  have hz : placed l B y y p.1/y = r := by
    unfold placed baseRoot r;field_simp;ring
  have hw : placed l B y (y+g) (secondOffset p y)/y = r+e*h := by
    unfold placed baseRoot r e h secondOffset v
    rw [Complex.ofReal_add]
    field_simp
    ring
  simp only [divided,parameters,Prod.mk_eq_zero,Complex.ofReal_inv,Complex.ofReal_div] at hf
  change residual l d (-I^l) (k*e*θ) r p.1 = 0 ∧
    mixed l d (-I^l) θ φ r p.1 h v k e = 0 at hf
  have hh := mixed_step l d (-I^l) θ φ r p.1 h v k e
  rw [hf.2,mul_zero,hf.1,sub_zero] at hh
  rw [placed_zero _ _ _ hB hy,placed_zero _ _ _ hB hy,he,hδ,hz,hw,Complex.ofReal_div,
    div_eq_mul_inv (p.2.2:ℂ)]
  exact ⟨hf.1,hh.symm⟩

end AdjacentSystem
end Auto

end CyclicDelay
