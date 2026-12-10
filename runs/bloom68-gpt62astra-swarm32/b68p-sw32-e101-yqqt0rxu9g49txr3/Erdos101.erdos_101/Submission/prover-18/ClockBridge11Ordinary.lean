import Submission.ClockBridge11
import Submission.OrdinaryRosterGeometry29
import Submission.TrueClocks11OrdinaryUse

/-! # Samplewise ambient-name entry to ClockBridge11

Use before or after any stochastic thinning: all hypotheses concern the very
same displayed ordinary layout. No changes to the measure or action here.
-/
namespace Erdos101.ClockBridge11Ordinary

open Set Filter MeasureTheory Ordinary29 TrueClocks11 TrueClocks11OrdinaryUse ClockBridge11
open scoped Topology
noncomputable section

variable {Ω Γ : Type*} [MeasurableSpace Ω]

/-- Intersect with the active name set, retaining the original ambient IDs. -/
def liveNames (D : Layout Ω) (x : Ω) (S : Finset ℕ) : Finset (D.line x) :=
  open Classical in Finset.subtype (· ∈ D.line x) S

@[simp] theorem mem_liveNames {D : Layout Ω} {x : Ω} {S : Finset ℕ} (i : D.line x) :
    i ∈ liveNames D x S ↔ (i : ℕ) ∈ S := by
  classical exact Finset.mem_subtype

theorem card_liveNames_le (D : Layout Ω) (x : Ω) (S : Finset ℕ) :
    (liveNames D x S).card ≤ S.card := by
  classical
  exact (Finset.card_subtype _ _).le.trans (Finset.card_filter_le _ _)

/-- Project the retained active-subtype roster back to the *exact* ambient one.
Inactive dummies in `bad` are harmless. -/
theorem map_live_keep (D : Layout Ω) (x : Ω) (R : ℝ) (bad : Finset ℕ) :
    ((liveNames D x (D.slab x R)) \ liveNames D x bad).map (Function.Embedding.subtype _) = D.slab x R \ bad := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simpa only [Finset.mem_sdiff, mem_liveNames, Function.Embedding.subtype_apply] using hj
  · intro hi
    have hj := (D.mem_slab.mp (Finset.mem_sdiff.mp hi).1).1
    exact Finset.mem_map.mpr ⟨⟨i,hj⟩,by simpa only [Finset.mem_sdiff, mem_liveNames] using hi,rfl⟩

variable [StandardBorelSpace Ω] [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω]
    {v : Γ →+ Plane} {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel v μ) (x : Ω)

/-- The exact f593 geometry uses active event names; the source f628 `roster`
counts active/incident ambient names. This is where that change of type occurs. -/
theorem good_geometry (i : O.layout.line x) {a R L : ℝ}
    (H : Good ((roster O.layout).hit x i.val) ((roster O.layout).time x) a R L) :
    Good ((O.geometry x).Incident i) (O.geometry x).time a R L := by
  have eqn : (O.geometry x).Incident i =
      (fun e : O.layout.event x => (roster O.layout).incident x i.val e.val) := by
    funext e; apply propext; rw [WindowGeom25.incident_iff_exists]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,congrArg Subtype.val hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,Subtype.ext hk⟩
  rw [eqn]; exact (roster O.layout).good_active H

/-- Geometry contributes no extra hypotheses beyond choosing the clock/width
constants. In particular `position` is proved on the active event subtype. -/
theorem parameters {q a β ρ : ℝ} (hq : 1 < q) (hnext : q ≤ 1+β) (ha : 0 < a)
    (hρ : 0 < ρ) (hsmall : 4*a*(2*O.M) ≤ 1) (henter : β ≤ a*O.Δ) :
    Parameters (O.geometry x) q a β ρ O.Δ O.M := by
  refine ⟨hq,hnext,ha,hρ,O.gap_pos,hsmall,henter,(O.gap_spread x).1,
    fun i => O.bound x i i.prop,?_⟩
  exact fun {e f} h => Subtype.ext (O.distinct_sites x e.prop f.prop h)

/-- Physical stochastic outputs can all be stated using ℕ names and exact f558
slabs. No reindexing of the ratios or rates by a dependent line enumeration. -/
theorem movingSlabs (bad : ℕ → Finset ℕ) {q a β ρ C : ℝ} (hq : 0 < q)
    (hbad : Tendsto (fun n => ((bad n).card : ℝ) / q^n) atTop (𝓝 0))
    (heach : ∀ i ∈ O.layout.line x, ∀ᶠ n in atTop, i ∉ bad n)
    (hsize : ∀ᶠ n in atTop, ((O.layout.slab x (q^n)).card : ℝ) ≤ C*q^n)
    (hgood : ∀ᶠ n in atTop, ∀ i ∈ O.layout.slab x ((1+β)*q^n), i ∉ bad n →
      Good ((roster O.layout).hit x i) ((roster O.layout).time x) a (q^n) (ρ*q^n)) :
    MovingSlabs (O.geometry x) (fun n => liveNames O.layout x (O.layout.slab x (q^n)))
      (fun n => liveNames O.layout x (bad n)) q a β ρ C := by
  apply MovingSlabs.of_good
  · intro n i
    rw [mem_liveNames,O.layout.mem_slab]
    exact and_iff_right i.prop
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0) tendsto_const_nhds hbad
    · filter_upwards with n; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le n)
    · filter_upwards with n
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_liveNames_le O.layout x (bad n))
        (pow_nonneg hq.le n)
  · intro i
    exact (heach _ i.prop).mono fun _ h => fun hi => h ((mem_liveNames i).1 hi)
  · filter_upwards [hsize] with n h
    exact le_trans (by exact_mod_cast card_liveNames_le O.layout x (O.layout.slab x (q^n))) h
  · filter_upwards [hgood] with n h
    intro i hi hb
    exact good_geometry O x i (h i.val (O.layout.mem_slab.mpr ⟨i.prop,hi⟩)
      (fun hi' => hb ((mem_liveNames i).2 hi')))

/-- Smoke against f593's actual seed theorem, including its rank-decreasing output. -/
theorem seed_ranks {S B : ℕ → Finset (O.layout.line x)} {q a β ρ C : ℝ}
    (D : MovingSlabs (O.geometry x) S B q a β ρ C)
    (P : Parameters (O.geometry x) q a β ρ O.Δ O.M) :
    ∃ s, (∀ i, RulerSeed.Reached (S s) (RulerSeed.fourParents (RulerBridge.rowLabels (O.geometry x).lab)
      (O.geometry x).m (O.geometry x).time) i) ∧
      ∃ r, RulerSeed.RulerRanks (S s) (RulerSeed.fourParents (RulerBridge.rowLabels (O.geometry x).lab)
        (O.geometry x).m (O.geometry x).time) r := by
  obtain ⟨B',H⟩ := D.recovery P
  exact O.seed_of_clocks x S B' P.one_lt (half_pos P.rate_pos) H.little H.new_shell
    (fun i => (H.each i).frequently)

end
end Erdos101.ClockBridge11Ordinary
