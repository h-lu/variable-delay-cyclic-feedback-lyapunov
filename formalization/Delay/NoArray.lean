module

public import Delay.VisitLimit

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

variable {γ : ℝ} {u : ℕ → ℕ → ℕ}

/-- Compactness on the actual generalized spectral coordinates, with an
independent scalar normalization at each observation. -/
theorem no_array (hg : 0 < γ) (hp : f.Protects γ) (hu : Escaping u)
    (x : ℕ → History c) (hx : ∀ n, f.P 1 0 (x n) = x n)
    (h : ∀ i, ∀ᶠ n in along, (f.A 0^u i n) (x n) ≠ 0 ∧
      f.Weak γ ((f.A 0^u i n) (x n))) : False := by
  have hs := f.slice one_pos 0
  let M := f.M 0
  let : Fintype (AtLeastOne M) := hs.cut.finite_values.fintype
  choose X hX hsum using fun n => high_sum hs (hx n)
  let Y (i n : ℕ) := step (X n) (u i n)
  let a (i n : ℕ) := ‖Y i n‖⁻¹
  let W (i n : ℕ) := Sp.normalize (Y i n)
  have hv (i : ℕ) : ∀ᶠ n in along, Sp.Frame (W i n) ∧
      total (W i n) = a i n • (f.A 0^u i n) (x n) ∧ f.Weak γ (total (W i n)) := by
    filter_upwards [h i] with n hn
    have hh := normalized_frame (Valid.step (x := X n) (hX n) (u i n))
      (sum_step hs.ext (hsum n) (u i n)) hn.1
    refine ⟨hh.1,hh.2,?_⟩
    unfold W Y
    rw [hh.2]
    exact hn.2.scale _
  choose y hy ht using fun i => frame_limit hs (y := W i) ((hv i).mono fun _ hn => hn.1)
  obtain ⟨z,hz,hz'⟩ := frame_limit hs (y := y) (Eventually.of_forall hy)
  have he (j : AtLeastOne M) : M (z j) = j.val • z j := by
    have hh (i : ℕ) : Tendsto (fun n => (a i n : ℂ) • (M^u i n) (X n j)) along (𝓝 (y i j)) := by
      apply (tendsto_pi_nhds.mp (ht i) j).congr'
      filter_upwards with n
      ext1 θ
      funext j'
      exact Complex.real_smul
    exact eigen_limit (value_ne j) (fun n => Valid.end_of_chain hs (hX n) j)
      hu.spaced hh (tendsto_pi_nhds.mp hz' j)
  have hd (i : ℕ) : Tendsto (fun n => a i n • (f.A 0^u i n) (x n)) along (𝓝 (total (y i))) :=
    (total_limit (ht i)).congr' ((hv i).mono fun _ hn => hn.2.1)
  have ha := fun r hr => f.double_projection (r := r) hr hu hd (total_limit hz')
  obtain ⟨j,hj⟩ := hz.pure hs ha he
  have hb (i : ℕ) : f.Weak γ (total (y i)) :=
    f.weak_limit ((hv i).mono fun _ hn => hn.2.2) (total_limit (ht i))
  exact f.weak_absurd hg hp (f.rate 0 j.property.2 j.property.1) hj hz.nonzero
    (f.weak_limit (Eventually.of_forall hb) (total_limit hz'))

end Floquet


end CyclicDelay
