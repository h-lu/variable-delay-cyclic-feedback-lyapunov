module

public import Delay.Closing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- Successive physical times in the ordered circuit. The extension past m
is constant, for induction without dependent casts. -/
def partialClock (η : Arguments c) : ℕ → ℝ → ℝ
  | 0 => id
  | k+1 => if h : k < c.m then η.read (sender ⟨k,h⟩) ∘ partialClock η k
    else partialClock η k

def aligned (η : Arguments c) (t : ℝ) : Cut c := fun i => partialClock η i.val t

def breadth (c : Cycle) : ℝ := c.m*c.r

variable {η : Arguments c} {i : Row c} {t s a z : ℝ}

theorem breadth_ge (c : Cycle) : c.r ≤ breadth c := by
  apply le_mul_of_one_le_left c.hr.le
  exact_mod_cast le_trans (by decide : 1 ≤ 2) c.hm

theorem breadth_pos (c : Cycle) : 0 < breadth c := c.hr.trans_le (breadth_ge c)

theorem partialClock_fold (η : Arguments c) (t : ℝ) (k : ℕ) (hk : k ≤ c.m) :
    partialClock η k t =
    Fin.foldl k (fun v j => η.read (sender (Fin.castLE hk j)) v) t := by
  induction k with
  | zero => rw [Fin.foldl_zero]; rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last,partialClock,dite_eq_left (show k < c.m from hk),Function.comp_apply,
      ih (Nat.le_of_succ_le hk)]
    rfl

theorem partialClock_circuit (η : Arguments c) (t : ℝ) :
    partialClock η c.m t = circuit η t := partialClock_fold η t c.m le_rfl

theorem partialClock_step (η : Arguments c) (i : Row c) (t : ℝ) :
    partialClock η (i.val+1) t = η.read (sender i) (aligned η t i) := by
  rw [partialClock,dite_eq_left i.isLt]; rfl

theorem aligned_first (η : Arguments c) (t : ℝ) : aligned η t (first c) = t := rfl

theorem aligned_succ (η : Arguments c) (t : ℝ) (hi : i ≠ lastRow c) :
    aligned η t (sender i) = η.read (sender i) (aligned η t i) := by
  change partialClock η (sender i).val t = _
  rw [(successor_nonlast i hi).1,partialClock_step]

theorem aligned_last (η : Arguments c) (t : ℝ) :
    η.read (first c) (aligned η t (lastRow c)) = circuit η t := by
  have he := partialClock_step η (lastRow c) t
  rw [(successor_last c).1,show (lastRow c).val+1 = c.m by
    have := c.hm; simp only [lastRow]; omega,partialClock_circuit] at he
  exact he.symm

theorem partialClock_antitone (η : Arguments c) (t : ℝ) :
    Antitone (fun k => partialClock η k t) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [partialClock]
  split
  · exact sub_nonpos.mp (η.band _ _).2
  · exact le_rfl

theorem partialClock_band (η : Arguments c) (k : ℕ) (t : ℝ) :
    t-k*c.r ≤ partialClock η k t ∧ partialClock η k t ≤ t := by
  refine ⟨?_,partialClock_antitone η t (Nat.zero_le k)⟩
  induction k with
  | zero => simp [partialClock]
  | succ k ih =>
    rw [partialClock,Nat.cast_succ]
    split
    · next h =>
      rw [Function.comp_apply]
      linarith [(η.band (sender ⟨k,h⟩) (partialClock η k t)).1]
    · linarith [c.hr]

theorem circuit_band (η : Arguments c) (t : ℝ) :
    t-breadth c ≤ circuit η t ∧ circuit η t ≤ t := by
  rw [← partialClock_circuit]
  exact partialClock_band _ _ _

theorem aligned_band (η : Arguments c) (t : ℝ) (i : Row c) :
    circuit η t ≤ aligned η t i ∧ aligned η t i ≤ t := by
  rw [← partialClock_circuit]
  exact ⟨partialClock_antitone η t i.isLt.le,(partialClock_band _ _ _).2⟩

theorem lower_aligned (η : Arguments c) (t : ℝ) (hi : i ≠ first c) :
    lowerTime η (aligned η t) i = aligned η t i := by
  have h : receiver i ≠ lastRow c := by
    intro he
    apply hi
    rw [← sender_receiver i,he,(successor_last _).1]
  have hh := aligned_succ η t h
  rw [sender_receiver] at hh
  exact hh.symm

theorem lower_aligned_first (η : Arguments c) (t : ℝ) :
    lowerTime η (aligned η t) (first c) = circuit η t := by
  rw [Variation.lower_first,aligned_last]

theorem aligned_feasible (η : Arguments c) (t : ℝ) : FeasibleCut η (aligned η t) := by
  refine ⟨fun _ _ h => partialClock_antitone η t h,?_⟩
  intro i
  by_cases hi : i = first c
  · rw [hi,lower_aligned_first,aligned_first]; exact (circuit_band _ _).2
  · exact (lower_aligned η t hi).le

theorem Clocks.partial_iso (hη : Clocks η) (k : ℕ) :
    StrictMono (partialClock η k) ∧ Function.Surjective (partialClock η k) := by
  induction k with
  | zero => exact ⟨strictMono_id,Function.surjective_id⟩
  | succ k ih =>
    rw [partialClock]
    split
    · exact ⟨(hη _).2.comp ih.1,(hη.onto _).comp ih.2⟩
    · exact ih

def Clocks.alignIso (hη : Clocks η) (i : Row c) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (hη.partial_iso i.val).1 (hη.partial_iso i.val).2

theorem Clocks.aligned_cont (hη : Clocks η) (i : Row c) :
    Continuous (fun t => aligned η t i) := (hη.alignIso i).continuous

theorem Clocks.aligned_strict (hη : Clocks η) (i : Row c) :
    StrictMono (fun t => aligned η t i) := (hη.partial_iso i.val).1

theorem Clocks.aligned_mono (hη : Clocks η) : Monotone (aligned η) :=
  fun _ _ h i => (hη.aligned_strict i).monotone h

theorem Clocks.circuit_cont (hη : Clocks η) : Continuous (circuit η) := by
  rw [show circuit η = (fun t => η.read (first c) (aligned η t (lastRow c))) from
    funext fun t => (aligned_last η t).symm]
  exact (hη _).1.comp (hη.aligned_cont _)

theorem Clocks.circuit_strict (hη : Clocks η) : StrictMono (circuit η) := by
  intro u v h
  rw [← aligned_last,← aligned_last]
  exact (hη _).2 (hη.aligned_strict _ h)

theorem Clocks.circuit_left (hη : Clocks η) (t : ℝ) :
    Tendsto (circuit η) (𝓝[<] t) (𝓝[<] (circuit η t)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨hη.circuit_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu using hη.circuit_strict hu

def Clocks.alignedPath (hη : Clocks η) (i : Row c) (s : ℝ) : Cut c :=
  aligned η ((hη.alignIso i).symm s)

theorem Clocks.path_time (hη : Clocks η) (i : Row c) (s : ℝ) :
    hη.alignedPath i s i = s := (hη.alignIso i).apply_symm_apply s

theorem Clocks.path_at (hη : Clocks η) (i : Row c) (t : ℝ) :
    hη.alignedPath i (aligned η t i) = aligned η t :=
  congrArg (aligned η) ((hη.alignIso i).symm_apply_apply t)

theorem Clocks.path_feasible (hη : Clocks η) (i : Row c)
    (ha : a < circuit η t) (hz : t ≤ z) :
    Variation.PathAt η (hη.alignedPath i) i (aligned η t i) a z := by
  refine ⟨fun _ => aligned_feasible _ _,hη.path_time i,
    fun k => (hη.aligned_cont k).comp (hη.alignIso i).symm.continuous,
    hη.aligned_mono.comp (hη.alignIso i).symm.monotone,?_,?_⟩
  · intro k; rw [hη.path_at]; exact ha.trans_le (aligned_band _ _ _).1
  · intro k; rw [hη.path_at]; exact (aligned_band _ _ _).2.trans hz

end CyclicDelay
