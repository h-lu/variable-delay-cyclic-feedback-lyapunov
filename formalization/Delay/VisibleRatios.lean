module

public import Delay.ScaledMinor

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

open Asymptotic
variable {Q : ℕ → Coeff c} {Z W : ℕ → ℂ}

def preRatio (q : Coeff c) (η : Arguments c) (z : ℂ) :=
  conti (scaledA q z) (scaledB q η z)

def postRatio (q : Coeff c) (η : Arguments c) (z : ℂ) :=
  stepC (scaledA q z) (scaledB q η z)

theorem post_val (q : Coeff c) (η : Arguments c) (hz : z ≠ 0) (i : Row c) :
    z^2 * postRatio q η z i =
      z*(z-q.a i 0)*preRatio q η z i -
        edge q η z (previous i)*reverse q i*preRatio q η z (previous i) := by
  change z^2 * (scaledA q z i * preRatio q η z i -
    scaledB q η z i * preRatio q η z (previous i)) = _
  rw [scaledA,scaledB,mainDiag,minor_reverse]
  field_simp

theorem Kernel.ratio_eq (h : Kernel q η z u) (hz : z ≠ 0) (i : Row c) :
    z*postRatio q η z i*u i = preRatio q η z i*(edge q η z i*u (sender i)) := by
  induction i using row_induction with
  | h₀ =>
    have hh := post_val q η hz (first c)
    have hg := h (first c)
    rw [zero_reverse,Complex.ofReal_zero] at hh hg
    apply mul_left_cancel₀ hz
    unfold edge at *
    linear_combination (u (first c))*hh + z*preRatio q η z (first c)*hg
  | h i hi ih =>
    let j := sender i
    have he : postRatio q η z i = preRatio q η z j := (conti_next _ _ hi).symm
    have hh := post_val q η hz j
    rw [show previous j = i from prev_sender hi] at hh
    rw [he] at ih
    have hg := h j
    rw [show previous j = i from prev_sender hi] at hg
    apply mul_left_cancel₀ hz
    change z * (z * postRatio q η z j * u j) =
      z * (preRatio q η z j * (edge q η z j * u (sender j)))
    change z * preRatio q η z j * u i = preRatio q η z i * (edge q η z i * u j) at ih
    unfold edge at *
    linear_combination (u j)*hh + z*preRatio q η z j*hg + (reverse q j:ℂ)*ih

theorem visible_of_ratios (hq : ConstantCase b J q)
    (hr : ∀ i, ∃ r : ℂ, r.im ≠ 0 ∧ ∀ u, Kernel q η z u →
      edge q η z i * u (sender i) = r * u i) : Seen q η z := by
  intro u hu hn
  have he (i : Row c) : u i ≠ 0 := by
    induction i using row_induction with
    | h₀ => exact hu.first_ne hq hn
    | h i _ ih =>
      obtain ⟨r,hr,hg⟩ := hr i
      have hh : r ≠ 0 := fun he => hr (congrArg Complex.im he)
      exact right_ne_zero_of_mul ((hg u hu).trans_ne (mul_ne_zero hh ih))
  intro i
  obtain ⟨r,hr,hg⟩ := hr i
  exact ⟨he i,r,hr,hg _ hu⟩

theorem scaled_direction (h : Vertical Z) (hv : Tendsto W along (𝓝 1)) :
    ∀ᶠ n in along, (Z n * W n).im ≠ 0 := by
  have hh := to_imag (Tendsto.mul h hv)
  rw [mul_one,Complex.I_im] at hh
  filter_upwards [hh.eventually_ne one_ne_zero] with n hn
  intro he
  apply hn
  rw [div_mul_eq_mul_div,Complex.div_ofReal_im,he,zero_div]

theorem Negligible.pre (h : Negligible η Q Z) (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (i : Row c) : Tendsto (fun n => preRatio (Q n) η (Z n) i) along (𝓝 1) := by
  have hh (i : Row c) : Tendsto (fun n => scaledA (Q n) (Z n) i) along (𝓝 1) := by
    simpa only [add_zero,scaledA] using moving_diag hv hz (tendsto_const_nhds (x := (0:ℂ))) i
  have he := conti_limit (A := fun _ : Row c => 1) (B := 0) hh h i
  simpa only [preRatio,conti_prod,before,Finset.prod_const_one] using he

theorem Negligible.post (h : Negligible η Q Z) (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (i : Row c) : Tendsto (fun n => postRatio (Q n) η (Z n) i) along (𝓝 1) := by
  have ha := moving_diag hv hz (tendsto_const_nhds (x := (0:ℂ))) i
  have he := (ha.mul (h.pre hv hz i)).sub ((h i).mul (h.pre hv hz (previous i)))
  simpa only [postRatio,stepC,scaledA,preRatio,add_zero,one_mul,zero_mul,sub_zero] using he

theorem Negligible.seen (h : Negligible η Q Z) (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (hu : Vertical Z) : ∀ᶠ n in along, Seen (Q n) η (Z n) := by
  have hh (i : Row c) : ∀ᶠ n in along, ∃ r : ℂ, r.im ≠ 0 ∧ ∀ u, Kernel (Q n) η (Z n) u →
      edge (Q n) η (Z n) i * u (sender i) = r*u i := by
    have hl := (h.post hv hz i).div (h.pre hv hz i) one_ne_zero
    rw [div_one] at hl
    filter_upwards [hz.nz,(h.pre hv hz i).eventually_ne one_ne_zero,scaled_direction hu hl]
      with n hn hd hi
    refine ⟨_,hi,fun u hk => ?_⟩
    rw [Pi.div_apply,← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff hd,mul_comm]
    exact (hk.ratio_eq hn _).symm
  exact (eventually_all.mpr hh).mono fun n hn => visible_of_ratios (hv.bounds n) hn

end Auto

end CyclicDelay
