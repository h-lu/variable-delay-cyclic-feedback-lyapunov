module

public import Delay.Tests

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic

theorem of_closure {X : Type} [TopologicalSpace X] [FrechetUrysohnSpace X]
    {S : Set X} {z : X} (h : z ∈ closure S) :
    ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧ Tendsto u along (𝓝 z) := by
  obtain ⟨u,hu,he⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨u,hu,he.mono_left along_le⟩

theorem neighborhood {X : Type} [TopologicalSpace X] [FrechetUrysohnSpace X]
    {P : X → Prop} {z : X} (h : ∀ u : ℕ → X, Tendsto u along (𝓝 z) → ∀ᶠ n in along, P (u n)) :
    ∀ᶠ v in 𝓝 z, P v := by
  by_contra hn
  have he : z ∈ closure {v | ¬P v} := mem_closure_iff_frequently.mpr (not_eventually.mp hn)
  obtain ⟨u,hu,ht⟩ := of_closure he
  obtain ⟨n,hn⟩ := (h u ht).exists
  exact hu n hn

theorem clock_constant {η : Arguments c} (hη : Clocks η) :
    ClockConvergence (fun _ => η) η :=
  fun i _ _ hu => (hη i).1.continuousAt.tendsto.comp hu

end Asymptotic

open Asymptotic Variation

variable {f : ℕ → Arguments c} {η : Arguments c} {t ρ : ℕ → ℝ}
  {φ : ℕ → History c} {ψ : History c} {s K H δ C : ℝ} {k : ℕ}

theorem Relaxed.limit (hf : Tendsto φ along (𝓝 ψ)) (hρ : Tendsto ρ along (𝓝 δ))
    (h : ∀ᶠ n in along, Relaxed (φ n) K (ρ n)) : Relaxed ψ K δ := by
  intro u v
  exact le_of_tendsto_of_tendsto
    ((hf.eval (tendsto_const_nhds (x := u))).sub (hf.eval (tendsto_const_nhds (x := v)))).norm
    ((hρ.const_add (K*|u.val-v.val|)).mul hf.norm) (h.mono fun _ hn => hn u v)

theorem Relaxed.persist (h : Relaxed ψ H δ) (hf : Tendsto φ along (𝓝 ψ))
    (hψ : ψ ≠ 0) (hk : H ≤ K) (hd : δ < C) : ∀ᶠ n in along, Relaxed (φ n) K C := by
  have : Nonempty (Window c) := ⟨origin c⟩
  unfold Relaxed
  apply along_all
  intro u
  apply along_all
  intro v
  obtain ⟨u',hu⟩ := finite_limit u
  obtain ⟨v',hv⟩ := finite_limit v
  have ht := (((tendsto_subtype_rng.mp hu).sub (tendsto_subtype_rng.mp hv)).abs.const_mul K)
  have he := ((hf.eval hu).sub (hf.eval hv)).norm
  have hh := (h u' v').trans_lt (mul_lt_mul_of_pos_right
    (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hd)
    (norm_pos_iff.mpr hψ))
  exact (he.eventually_lt ((ht.add_const C).mul hf.norm) hh).mono fun _ hn => hn.le

theorem Test.limit (hc : ClockConvergence f η) (ht : Tendsto t along (𝓝 s))
    (hf : Tendsto φ along (𝓝 ψ)) (hρ : Tendsto ρ along (𝓝 δ)) (hd : 0 ≤ δ)
    (h : ∀ᶠ n in along, Test (f n) K (ρ n) k (t n) (φ n)) : Test η K δ k s ψ := by
  have he := frame_history hc ht hf
  refine ⟨he.lower (hf.norm.div_const K) (h.mono fun _ hn => hn.active),
    Relaxed.limit hf hρ (h.mono fun _ hn => hn.regular),?_⟩
  have hh := he.count_lower hρ hd (N := k) (by
    filter_upwards [h] with n hn
    rw [extendHistory_at]; exact hn.count)
  rwa [extendHistory_at] at hh

theorem Test.persist (h : Test η H δ k s ψ)
    (hc : ClockConvergence f η) (ht : Tendsto t along (𝓝 s))
    (hf : Tendsto φ along (𝓝 ψ)) (hψ : ψ ≠ 0)
    (hh : 0 < H) (hk : H < K) (hd : 0 ≤ δ) (hC : δ < C) :
    ∀ᶠ n in along, Test (f n) K C k (t n) (φ n) := by
  have he := frame_history hc ht hf
  have ha := he.upper (hf.norm.div_const K) (div_lt_div_of_pos_left (norm_pos_iff.mpr hψ) hh hk)
    h.active
  have hcnt := he.count_upper (tendsto_const_nhds (x := C)) hd hC (by rwa [extendHistory_at])
  simp only [extendHistory_at] at hcnt
  filter_upwards [ha,h.regular.persist hf hψ hk.le hC,hcnt] with n hn hr hl
  exact ⟨hn,hr,hl.trans h.count⟩

theorem Test.interior (h : Test η H δ k s ψ) (hη : Clocks η) (hψ : ψ ≠ 0)
    (hh : 0 < H) (hk : H < K) (hd : 0 ≤ δ) (hC : δ < C) :
    ∀ᶠ z in 𝓝 (s,ψ), Test η K C k z.1 z.2 :=
  neighborhood fun _ hu =>
    h.persist (clock_constant hη) hu.fst_nhds hu.snd_nhds hψ hh hk hd hC

end CyclicDelay
