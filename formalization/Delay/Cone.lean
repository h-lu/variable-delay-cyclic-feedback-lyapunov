module

public import Delay.System

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {p : Parameters} {k : Constants} {w : RankBounds} {s t a : ℝ}
  {x y : History c} {n m : ℕ}

theorem Inside.larger {V : Index c} (hx : Inside V n s x) (hm : n ≤ m) : Inside V m s x :=
  le_trans hx (ENat.natCast_le_natCast.mpr hm)

theorem Avoids.smaller {V : Index c} (hx : Avoids V m s x) (hm : n ≤ m) : Avoids V n s x :=
  fun h => hx ⟨h.1,h.2.larger hm⟩

namespace System

variable (H : System c p k w)

def seed := Classical.choose H.planes

theorem seed_dim (hn : Level c k.P n) (s : ℝ) : Dim (H.seed n s) (rankAt H.d.η n) :=
  (Classical.choose_spec H.planes n hn s).1

theorem seed_in (hn : Level c k.P n) (hx : x ∈ H.seed n s) : H.Cone n s x :=
  (Classical.choose_spec H.planes n hn s).2.1 x hx

theorem moments (hn : Level c k.P n) (hx : H.Cone n s x) :
    w.b * ‖x‖ ≤ ‖CyclicDelay.moments H.d.η n s x‖ :=
  (Classical.choose_spec H.planes n hn s).2.2.2.2 x hx

theorem null_moments (hn : Level c k.P n) (he : Moment.map H.d.η n s x = 0) :
    H.Outside n s x := by
  rintro ⟨hne,hi⟩
  have hh := H.moments hn hi
  change CyclicDelay.moments H.d.η n s x = 0 at he
  rw [he,norm_zero] at hh
  exact (mul_pos w.positive.1 (norm_pos_iff.mpr hne)).not_ge hh

theorem scale (hi : H.Cone n s x) (a : ℝ) : H.Cone n s (a • x) :=
  H.common.2.2.1 n _ _ hi a

theorem neg (hi : H.Cone n s x) : H.Cone n s (-x) := by simpa using H.scale hi (-1)

theorem cone_closed (n : ℕ) (s : ℝ) : IsClosed {x | H.Cone n s x} :=
  (H.closed n).preimage (continuous_const.prodMk continuous_id)

theorem avoid (ht : s ≤ t) (hh : H.Outside n t (H.U t s y)) : H.Outside n s y :=
  fun hz => hh ⟨H.live ht hz.2 hz.1,H.forward ht hz.2⟩

theorem backward (ha : a ≤ s) (ht : s ≤ t) (hh : H.Outside n t (H.U t a y)) :
    H.Outside n s (H.U s a y) := H.avoid ht (by rwa [H.comp ha ht])

theorem persists (ht : s ≤ t) (hh : H.StaysOut n s y) : H.StaysOut n t (H.U t s y) :=
  fun v hv => by rw [H.comp ht hv]; exact hh _ (ht.trans hv)

theorem outside (hh : H.StaysOut n s y) : H.Outside n s y := by
  simpa only [H.initial] using hh s le_rfl

theorem scale_out (hh : H.Outside n s y) (a : ℝ) : H.Outside n s (a • y) := by
  rintro ⟨he,hi⟩
  have ha : a ≠ 0 := by rintro rfl; simp at he
  exact hh ⟨by intro hz; simp [hz] at he,by simpa only [inv_smul_smul₀ ha] using H.scale hi a⁻¹⟩

theorem sum_live (hi : H.Cone n s x) (he : x ≠ 0) (hh : H.Outside n s y) : x+y ≠ 0 := by
  intro hz
  have hy : y = -x := eq_neg_of_add_eq_zero_right hz
  exact hh ⟨hy.trans_ne (neg_ne_zero.mpr he),by rw [hy]; exact H.neg hi⟩

end System


end CyclicDelay
