module

public import Delay.Floquet
public import Delay.TestLimits

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {S T : ℕ → ℝ} {x : ℕ → History c}

theorem fixed_start (ht : Tendsto T along (𝓝 t)) (hx : Tendsto x along (𝓝 φ))
    (hs : ∀ᶠ n in along, s ≤ T n) :
    Tendsto (fun n => f.U (T n) s (x n)) along (𝓝 (f.U t s φ)) := by
  obtain ⟨y,_,_,hy⟩ := f.rep.trajectory s φ
  have ht' := ge_of_tendsto ht hs
  rw [hy t ht']
  apply ((continuous_segment y).continuousAt.tendsto.comp ht).congr_dist
  have hz := (hx.const_sub φ).norm.const_mul (f.W (t+1-s))
  rw [sub_self,norm_zero,mul_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [ht.eventually_lt_const (lt_add_one t),hs] with n hn hs'
  rw [Function.comp_apply,dist_eq_norm,← hy _ hs',← map_sub]
  exact f.bound hs' (sub_le_sub hn.le le_rfl) _

theorem fixed_end (hs : Tendsto S along (𝓝 s)) (hx : Tendsto x along (𝓝 φ)) (ht : s < t) :
    Tendsto (fun n => f.U t (S n) (x n)) along (𝓝 (f.U t s φ)) := by
  obtain ⟨y,hy,hf,hu⟩ := f.rep.trajectory s φ
  choose z hz hg hv using fun n => f.rep.trajectory (S n) (x n)
  have hx' : Tendsto (fun n => segment (z n) (S n)) along (𝓝 (segment y s)) := by
    simp only [hz,hy]; exact hx
  rw [hu _ ht.le]
  apply (f.laws.continue_at hs ht hg (hf t ht.le) hx').congr'
  exact (hs.eventually_lt_const ht).mono fun n hn => (hv n _ hn.le).symm

theorem joint (hs : Tendsto S along (𝓝 s)) (ht : Tendsto T along (𝓝 t))
    (hx : Tendsto x along (𝓝 φ)) (he : ∀ᶠ n in along, S n ≤ T n) :
    Tendsto (fun n => f.U (T n) (S n) (x n)) along (𝓝 (f.U t s φ)) := by
  rcases (le_of_tendsto_of_tendsto hs ht he).eq_or_lt with rfl|hlt
  · choose z hz hg hv using fun n => f.rep.trajectory (S n) (x n)
    rw [f.rep.initial]
    have hx' : Tendsto (fun n => segment (z n) (S n)) along (𝓝 φ) := by
      simp only [hz]; exact hx
    apply (moving_start (fun _ => f.laws) hs ht (he.mono fun n hn => hg n _ hn) hx').congr'
    exact he.mono fun n hn => (hv n _ hn).symm
  obtain ⟨u,hu,hu'⟩ := exists_between hlt
  have hb := (ht.eventually_const_lt hu').mono fun _ hn => hn.le
  rw [← f.rep.compose hu.le hu'.le]
  apply (f.fixed_start ht (f.fixed_end hs hx hu) hb).congr'
  filter_upwards [hs.eventually_lt_const hu,hb] with n hn hn'
  exact f.rep.compose hn.le hn' _

theorem inverse_A (hr : 0 < r) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, f.P r s φ = φ → ‖φ‖ ≤ C*‖f.A s φ‖ := by
  obtain ⟨C,hC,hb⟩ := (f.slice hr s).fast (b := r/2) ⟨half_pos hr,half_lt_self hr⟩
  have hp := half_pos hr
  refine ⟨(r/2)⁻¹*C,mul_pos (inv_pos.mpr hp) (one_pos.trans_le hC),fun x hx => ?_⟩
  rw [mul_assoc,le_inv_mul_iff₀ hp]
  simpa only [pow_one] using hb 1 x hx

theorem factor (hr : 0 < r) (hs : t ∈ Icc s (s+f.T)) (x : History c) :
    ∃ y, f.P r s y = y ∧ f.U t s y = f.P r t x ∧ f.A s y = f.P r s (f.U (s+f.T) t x) := by
  obtain ⟨v,hv,he⟩ := (f.slice hr t).back (f.idem hr t x) 1
  rw [pow_one] at he
  have ht := f.high hr hs.2 (show f.P r t v = v from hv)
  rw [f.perP r s] at ht
  have hh : f.U t s (f.U (s+f.T) t v) = f.P r t x := by
    nth_rw 1 [← f.per.operator f.bounded f.rep hs.1]
    rw [f.rep.compose hs.2 (add_le_add_left hs.1 _)]
    exact he
  refine ⟨_,ht,hh,?_⟩
  rw [← f.perP r s,f.transport hr hs.2,← hh,f.rep.compose hs.1 hs.2] 

theorem jointP (hr : 0 < r) (hs : Tendsto S along (𝓝 s)) (hx : Tendsto x along (𝓝 φ)) :
    Tendsto (fun n => f.P r (S n) (x n)) along (𝓝 (f.P r s φ)) := by
  let a := s-f.T/2
  have hm : s ∈ Ioo a (a+f.T) := by constructor <;> unfold a <;> linarith [f.Tpos]
  have ha := hs.eventually (Icc_mem_nhds hm.1 hm.2)
  obtain ⟨y,hy,hu,hv⟩ := f.factor hr (Ioo_subset_Icc_self hm) φ
  choose! z hz using fun n (hn : S n ∈ Icc a (a+f.T)) => f.factor hr hn (x n)
  obtain ⟨C,_,hC⟩ := f.inverse_A hr a
  have ht := (f.P r a).continuous.continuousAt.tendsto.comp (f.fixed_end hs hx hm.2)
  have he : Tendsto z along (𝓝 y) := by
    have hh := (ht.sub_const (f.P r a (f.U (a+f.T) s φ))).norm.const_mul C
    rw [sub_self,norm_zero,mul_zero] at hh
    apply tendsto_const_nhds.congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
    filter_upwards [ha] with n hn
    rw [dist_comm,dist_eq_norm,Function.comp_apply,← hv,← (hz n hn).2.2,← map_sub]
    exact hC _ (by rw [map_sub,hy,(hz n hn).1])
  rw [← hu]
  exact (f.fixed_start hs he (ha.mono fun _ hn => hn.1)).congr'
    (ha.mono fun n hn => (hz n hn).2.1)

end Floquet


end CyclicDelay
