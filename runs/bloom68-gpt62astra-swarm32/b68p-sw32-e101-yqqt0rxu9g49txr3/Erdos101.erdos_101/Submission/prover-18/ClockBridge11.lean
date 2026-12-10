import Submission.Scratch.RulerBridge12
import Submission.WindowClip25
import Submission.TrueClocks11

/-! # From exceptional line rosters to ruler seeds and bounded velocity strips

Everything here is deterministic on one sample. A clock counts distinct true event
names, not slot occurrences or all pair intersections. The exact slab is never
assumed to be good throughout. In the ruler argument the parents come from the
*preceding full slab*; in the velocity argument one uses the actual clipped slab.
-/

namespace Erdos101.ClockBridge11

open Filter Asymptotics WindowGeom25 WindowClip25 RulerSeed RulerBridge
open scoped Topology

variable {I E : Type*} {G : Geometry I E}

/-- Two honest finite windows, in the geometrically prescribed sign. Cardinality
bounds are non-strict; in particular the input need not absorb any additive error. -/
def InwardWindows (G : Geometry I E) (i : I) (a R L : ℝ) : Prop :=
  ∃ W : Window G i (a*R) (2*a*R), ∃ X : Window G i (3*a*R) (4*a*R),
    L ≤ (W.events.card : ℝ) ∧ L ≤ (X.events.card : ℝ)

/-- Weak lower counts, in both physical signs. No assumptions on the other labels
at the events or on how the witnessing subsets were selected. -/
def BothCounts (G : Geometry I E) (i : I) (a R L : ℝ) : Prop :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    (∃ A : Finset E, L ≤ (A.card : ℝ) ∧ ∀ e ∈ A, G.Incident i e ∧
      σ * G.time e ∈ Set.Icc (a*R) (2*a*R)) ∧
    (∃ D : Finset E, L ≤ (D.card : ℝ) ∧ ∀ e ∈ D, G.Incident i e ∧
      σ * G.time e ∈ Set.Icc (3*a*R) (4*a*R))

variable {i : I} {a R L : ℝ}

theorem counts_of_good (h : TrueClocks11.Good (G.Incident i) G.time a R L) :
    BothCounts G i a R L := by
  intro σ hσ
  obtain ⟨⟨A,hA,hAt⟩,⟨D,hD,hDt⟩⟩ := h σ hσ
  exact ⟨⟨A,hA.le,hAt⟩,⟨D,hD.le,hDt⟩⟩

theorem windows_of_counts (h : BothCounts G i a R L) : InwardWindows G i a R L := by
  obtain ⟨⟨A,hA,hAt⟩,⟨D,hD,hDt⟩⟩ := h (clock (G.slot i) (G.b i)) (clock_sign _ _)
  exact ⟨⟨A,fun e he => (hAt e he).1,fun e he => (hAt e he).2⟩,
    ⟨D,fun e he => (hDt e he).1,fun e he => (hDt e he).2⟩,hA,hD⟩

/-- Exactly the numerical and geometric constraints used to enter the old strip
from the new shell. `q ≤ 1 + β` allows slack in the stochastic strip radius. -/
structure Parameters (G : Geometry I E) (q a β ρ Δ M : ℝ) : Prop where
  one_lt : 1 < q
  next_le : q ≤ 1 + β
  a_pos : 0 < a
  rate_pos : 0 < ρ
  gap_pos : 0 < Δ
  small : 4*a*(2*M) ≤ 1
  enter : β ≤ a*Δ
  gap : G.Gap Δ
  slope : ∀ i, |G.m i| ≤ M
  position : Function.Injective (fun e => (G.time e, G.y e))

/-- The scale constraints are compatible for every positive gap and finite slope
bound. Choose these before counting any bad lines; no sample-dependent clocks. -/
theorem exists_scales (Δ M : ℝ) (hd : 0 < Δ) :
    ∃ a β q : ℝ, 0 < a ∧ 0 < β ∧ 1 < q ∧ q = 1+β ∧ 4*a*(2*M) ≤ 1 ∧ β ≤ a*Δ := by
  let a := 1 / (8*(|M|+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hβ := half_pos (mul_pos ha hd)
  refine ⟨a,a*Δ/2,1 + a*Δ/2,ha,hβ,by linarith only [hβ],rfl,?_,(half_lt_self (mul_pos ha hd)).le⟩
  calc 4*a*(2*M) = (8*M)/(8*(|M|+1)) := by dsimp [a]; ring
       _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [le_abs_self M])

/-- Samplewise moving-roster input. Only the cardinality and the clock assertion
have a common eventual cutoff; `clean` allows a different cutoff at each label.
It is harmless for `bad n` to contain extra labels outside the thick slab. -/
structure MovingSlabs (G : Geometry I E) (K bad : ℕ → Finset I) (q a β ρ C : ℝ) : Prop where
  mem_iff : ∀ n i, i ∈ K n ↔ |G.b i| ≤ q^n
  negligible : Tendsto (fun n => ((bad n).card : ℝ) / q^n) atTop (𝓝 0)
  clean : ∀ i, ∀ᶠ n in atTop, i ∉ bad n
  size : ∀ᶠ n in atTop, ((K n).card : ℝ) ≤ C*q^n
  windows : ∀ᶠ n in atTop, ∀ i, |G.b i| ≤ (1+β)*q^n → i ∉ bad n →
    InwardWindows G i a (q^n) (ρ*q^n)

variable {K bad : ℕ → Finset I} {q β ρ Δ M C : ℝ}

/-- Weak (≥) clock-count entry. The same constants work even if the count is
exactly the claimed lower bound at arbitrarily many scales. -/
theorem MovingSlabs.of_counts
    (hK : ∀ n i, i ∈ K n ↔ |G.b i| ≤ q^n)
    (hbad : Tendsto (fun n => ((bad n).card : ℝ) / q^n) atTop (𝓝 0))
    (heach : ∀ i, ∀ᶠ n in atTop, i ∉ bad n)
    (hsize : ∀ᶠ n in atTop, ((K n).card : ℝ) ≤ C*q^n)
    (hcounts : ∀ᶠ n in atTop, ∀ i, |G.b i| ≤ (1+β)*q^n → i ∉ bad n →
      BothCounts G i a (q^n) (ρ*q^n)) : MovingSlabs G K bad q a β ρ C :=
  ⟨hK,hbad,heach,hsize,hcounts.mono fun _ h i hi hb => windows_of_counts (h i hi hb)⟩

/-- Direct adapter for the output predicate of `TrueClocks11`. -/
theorem MovingSlabs.of_good
    (hK : ∀ n i, i ∈ K n ↔ |G.b i| ≤ q^n)
    (hbad : Tendsto (fun n => ((bad n).card : ℝ) / q^n) atTop (𝓝 0))
    (heach : ∀ i, ∀ᶠ n in atTop, i ∉ bad n)
    (hsize : ∀ᶠ n in atTop, ((K n).card : ℝ) ≤ C*q^n)
    (hgood : ∀ᶠ n in atTop, ∀ i, |G.b i| ≤ (1+β)*q^n → i ∉ bad n →
      TrueClocks11.Good (G.Incident i) G.time a (q^n) (ρ*q^n)) :
    MovingSlabs G K bad q a β ρ C :=
  MovingSlabs.of_counts hK hbad heach hsize (hgood.mono fun _ h i hi hb => counts_of_good (h i hi hb))

private theorem slope_ne_of_slot_ne {u v : I} (hd : 0 < Δ) (gap : G.Gap Δ)
    (hs : G.slot u ≠ G.slot v) : G.m u ≠ G.m v := by
  intro hm
  rcases lt_or_gt_of_ne hs with hz | hz <;> linarith only [gap hz, hd, hm]

private theorem siblings_row {e : E} (hd : 0 < Δ) (gap : G.Gap Δ) (hi : G.Incident i e) :
    Row (rowLabels G.lab) G.m i (Sib₁ G i e) (Sib₂ G i e) e := by
  obtain ⟨_,_,hj,hk,hjk⟩ := other_slots (G.slot i)
  refine ⟨⟨_,hi⟩,⟨_,rfl⟩,⟨_,rfl⟩,?_,?_,?_⟩ <;> apply slope_ne_of_slot_ne hd gap
  · simpa only [Sib₁, G.slot_lab] using hj.symm
  · simpa only [Sib₂, G.slot_lab] using hk.symm
  · simpa only [Sib₁, Sib₂, G.slot_lab] using hjk

/-- All counts are pre-clipping counts. The smaller rate `ρ/2` makes the natural
floor strictly smaller even if the weak real lower bound is attained exactly. -/
theorem twoClocks_of_windows (P : Parameters G q a β ρ Δ M) {S : Finset I}
    (hS : ∀ j, j ∈ S ↔ |G.b j| ≤ R) (hR : 0 < R) (hi : |G.b i| ≤ (1+β)*R)
    (H : InwardWindows G i a R (ρ*R)) :
    TwoClocks (rowLabels G.lab) G.m G.time S ⌊(ρ/2)*R⌋₊ i := by
  obtain ⟨W,X,hW,hX⟩ := H
  have hpos := mul_pos P.a_pos hR
  have hlt := mul_lt_mul_of_pos_right (half_lt_self P.rate_pos) hR
  have hhalf := mul_nonneg (half_pos P.rate_pos).le hR.le
  have old {lo hi' : ℝ} (Y : Window G i lo hi') (hl : a*R ≤ lo) (hu : hi' ≤ 4*a*R)
      {e : E} (he : e ∈ Y.events) : oldHit (rowLabels G.lab) G.m S i e := by
    have hinc := Y.true_event e he
    obtain ⟨h₁,h₂⟩ := siblings_in_thickened_strip G P.gap (spread_of_abs_le G P.slope)
      P.gap_pos.le hR P.a_pos P.small P.enter hi hinc
      ⟨hl.trans (Y.time_mem _ he).1, (Y.time_mem _ he).2.trans hu⟩
    exact ⟨_,(hS _).2 h₁,_,(hS _).2 h₂,siblings_row P.gap_pos P.gap hinc⟩
  refine ⟨W.events,X.events,(Nat.floor_lt hhalf).2 (hlt.trans_le hW),
    (Nat.floor_lt hhalf).2 (hlt.trans_le hX),
    fun _ he => old W le_rfl (by linarith only [hpos]) he,
    fun _ he => old X (by linarith only [hpos]) le_rfl he,?_⟩
  intro e he f hf heq
  have hsep := (normalized_gap G hR P.a_pos (W.time_mem e he) (X.time_mem f hf)).1
  rw [heq,sub_self,abs_zero] at hsep
  exact P.a_pos.not_ge hsep

abbrev AtScale (G : Geometry I E) (K : ℕ → Finset I) (q ρ : ℝ) (n : ℕ) (i : I) : Prop :=
  TwoClocks (rowLabels G.lab) G.m G.time (K n) ⌊(ρ/2)*q^n⌋₊ i

/-- The literal two-clock and cumulative hypotheses, with an allowed finite
prefix repair `B =ᶠ bad`. `each` is eventual, stronger than f500's `Frequently`. -/
structure Recovery (G : Geometry I E) (K bad B : ℕ → Finset I) (q ρ : ℝ) : Prop where
  agrees : B =ᶠ[atTop] bad
  little : (fun n => ((B n).card : ℝ)) =o[atTop] fun n => q^n
  cumulative : ∀ᶠ n in atTop, (∑ j ∈ Finset.range n, (B j).card) ≤ ⌊(ρ/2)*q^n⌋₊
  new_shell : ∀ n, ∀ i ∈ K (n+1), i ∉ K n → i ∉ B n → AtScale G K q ρ n i
  each : ∀ i, ∀ᶠ n in atTop, AtScale G K q ρ n i

private theorem radius_thick (P : Parameters G q a β ρ Δ M) (n : ℕ) :
    q^n ≤ (1+β)*q^n := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (P.one_lt.le.trans P.next_le)
    (pow_nonneg (zero_le_one.trans P.one_lt.le) n)

theorem MovingSlabs.eventually_mem (D : MovingSlabs G K bad q a β ρ C) (hq : 1 < q) (i : I) :
    ∀ᶠ n in atTop, i ∈ K n :=
  ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually (eventually_ge_atTop |G.b i|)).mono
    fun n h => (D.mem_iff n i).2 h

theorem MovingSlabs.recovery (D : MovingSlabs G K bad q a β ρ C) (P : Parameters G q a β ρ Δ M) :
    ∃ B, Recovery G K bad B q ρ := by
  classical
  have hq : 0 < q := zero_lt_one.trans P.one_lt
  have H : ∀ᶠ n in atTop, ∀ i, |G.b i| ≤ (1+β)*q^n → i ∉ bad n → AtScale G K q ρ n i :=
    D.windows.mono fun n h i hi hb =>
      twoClocks_of_windows P (D.mem_iff n) (pow_pos hq n) hi (h i hi hb)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp H
  let B (n : ℕ) := if n₀ ≤ n then bad n else K (n+1)
  have hagree : B =ᶠ[atTop] bad := (eventually_ge_atTop n₀).mono fun _ h => if_pos h
  have hlittle : (fun n => ((bad n).card : ℝ)) =o[atTop] fun n => q^n :=
    isLittleO_of_tendsto (fun n hn => ((pow_pos hq n).ne' hn).elim) D.negligible
  have hlittle' := hlittle.congr' (f₂ := fun n => ((B n).card : ℝ))
    (hagree.mono fun _ h => congrArg (fun T : Finset I => (T.card : ℝ)) h.symm) Filter.EventuallyEq.rfl
  refine ⟨B,hagree,hlittle',geometric_budget P.one_lt (half_pos P.rate_pos) hlittle',?_,?_⟩
  · intro n i hnext _ hb
    by_cases hn : n₀ ≤ n
    · have hthick : q^(n+1) ≤ (1+β)*q^n := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_right P.next_le (pow_nonneg hq.le n)
      exact h₀ n hn i (((D.mem_iff _ _).1 hnext).trans hthick) (by simpa only [B,if_pos hn] using hb)
    · exact (hb (by simpa only [B,if_neg hn] using hnext)).elim
  · intro i
    filter_upwards [H,D.eventually_mem P.one_lt i,D.clean i] with n hn hi hb
    exact hn i (((D.mem_iff _ _).1 hi).trans (radius_thick P n)) hb

/-- The full f500 endpoint on one actual exact intercept slab. -/
theorem MovingSlabs.exists_package (D : MovingSlabs G K bad q a β ρ C) (P : Parameters G q a β ρ Δ M) :
    ∃ n, (∀ i, Reached (K n) (fourParents (rowLabels G.lab) G.m G.time) i) ∧
      (∀ i, Nonempty (Ruler.Built G.lab (Subtype.val : K n → I) (coords G.m G.b) i)) ∧
      (seedField (K n) G.m G.b).FG ∧
      (∀ i, G.m i ∈ seedField (K n) G.m G.b ∧ G.b i ∈ seedField (K n) G.m G.b) ∧
      FiniteDimensional ℝ (flexSpace (rowLabels G.lab) G.m) ∧
      Module.finrank ℝ (flexSpace (rowLabels G.lab) G.m) ≤ (K n).card := by
  obtain ⟨B,H⟩ := D.recovery P
  have hm : Marked G.lab G.m G.b G.time G.y := fun e j => by
    rw [add_comm]; exact G.meet e j
  exact exists_package_of_clocks hm (hm.linear_of_injective_pos P.position) K B P.one_lt
    (half_pos P.rate_pos) H.little H.new_shell (fun i => (H.each i).frequently)

section Clipping

variable [DecidableEq I]

theorem MovingSlabs.eventually_subset_keep (D : MovingSlabs G K bad q a β ρ C) (hq : 1 < q)
    (F : Finset I) : ∀ᶠ n in atTop, F ⊆ K n \ bad n := by
  apply (eventually_all_finset F).2
  intro i _
  filter_upwards [D.eventually_mem hq i,D.clean i] with n hi hb
  exact Finset.mem_sdiff.mpr ⟨hi,hb⟩

/-- No choice of partner rosters: the slab is exactly `K n`, its keep set is
exactly `K n \\ bad n`. The clocks in `Strip` are pre-deletion true events. -/
theorem MovingSlabs.eventually_strips (D : MovingSlabs G K bad q a β ρ C) (P : Parameters G q a β ρ Δ M) :
    ∀ᶠ n in atTop, ∃ W : Strip G (q^n) a C (ρ/2), W.slab = K n ∧ W.keep = K n \ bad n := by
  have hq : 0 < q := zero_lt_one.trans P.one_lt
  filter_upwards [D.windows,D.size,D.negligible.eventually_lt_const (half_pos P.rate_pos)] with n hw hs hb
  have hR := pow_pos hq n
  have hsub : K n \ bad n ⊆ K n := Finset.sdiff_subset
  have hsub' : K n \ (K n \ bad n) ⊆ bad n := by
    rw [Finset.sdiff_sdiff_self_left]; exact Finset.inter_subset_right
  refine ⟨⟨K n,K n \ bad n,fun i => (D.mem_iff n i).symm,hsub,?_,?_,?_⟩,rfl,rfl⟩
  · exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hs
  · exact le_trans (by exact_mod_cast Finset.card_le_card hsub') ((div_lt_iff₀ hR).1 hb).le
  · intro i hi
    obtain ⟨W,X,hW,hX⟩ := hw i (((D.mem_iff _ i).1 (hsub hi)).trans (radius_thick P n))
      (Finset.mem_sdiff.mp hi).2
    exact ⟨W,X,by linarith only [hW],by linarith only [hX]⟩

theorem MovingSlabs.eventually_strips_cover (D : MovingSlabs G K bad q a β ρ C) (P : Parameters G q a β ρ Δ M)
    (F : Finset I) : ∀ᶠ n in atTop, ∃ W : Strip G (q^n) a C (ρ/2),
      W.slab = K n ∧ W.keep = K n \ bad n ∧ F ⊆ W.keep := by
  filter_upwards [D.eventually_strips P,D.eventually_subset_keep P.one_lt F] with n hw hF
  obtain ⟨W,hs,hk⟩ := hw
  exact ⟨W,hs,hk,hk ▸ hF⟩

/-- A common choice, not two unrelated existential scales: the *entire* fixed
ruler seed and any further finite test survive together in every late keep set.
The ruler trees themselves use the original true rows. -/
theorem MovingSlabs.exists_retained_seed (D : MovingSlabs G K bad q a β ρ C) (P : Parameters G q a β ρ Δ M)
    (F : Finset I) : ∃ s, (∀ i, Reached (K s) (fourParents (rowLabels G.lab) G.m G.time) i) ∧
      (∀ i, Nonempty (Ruler.Built G.lab (Subtype.val : K s → I) (coords G.m G.b) i)) ∧
      ∀ᶠ n in atTop, ∃ W : Strip G (q^n) a C (ρ/2), W.slab = K n ∧ W.keep = K n \ bad n ∧
        K s ∪ F ⊆ W.keep := by
  obtain ⟨s,hreach,hbuilt,_⟩ := D.exists_package P
  exact ⟨s,hreach,hbuilt,D.eventually_strips_cover P (K s ∪ F)⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Nonmodel is an assumption on a *physical* projective velocity. The output is
an actual `ArraySpec` on the very same retained labels as the scaled true-event
equations, with exact energy `q^n`, model orthogonality and an all-label bound.
Every prescribed fixed finite set survives on that same tail. -/
theorem MovingSlabs.eventually_bounded_residual (D : MovingSlabs G K bad q a β ρ C)
    (P : Parameters G q a β ρ Δ M) {Q : I → V} {w : I → ℝ × ℝ}
    (hf : AffineLift G Q) (hw : Flex G w) (hn : w ∉ LinearMap.range (model G Q)) (F : Finset I) :
    ∀ᶠ n in atTop, F ⊆ K n \ bad n ∧ ∃ z : ↥(K n \ bad n) → ℝ × ℝ,
      ModelResidual.ArraySpec (model G Q) w (K n \ bad n) (q^n) z ∧
      ScaledFlex G (K n \ bad n) (q^n) (extendArray (K n \ bad n) z) ∧
      ∀ j, weight (extendArray (K n \ bad n) z) j ≤ coordBound a Δ (2*M) C (ρ/2) := by
  classical
  have hq : 0 < q := zero_lt_one.trans P.one_lt
  have hC : 0 ≤ C := by
    obtain ⟨n,hs⟩ := D.size.exists
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hs) (pow_pos hq n)
  have hM : 0 ≤ M := by
    by_cases hI : Nonempty I
    · obtain ⟨i⟩ := hI
      exact (abs_nonneg _).trans (P.slope i)
    · exact (hn ⟨0,funext fun i => (hI ⟨i⟩).elim⟩).elim
  obtain ⟨F₀,_,H⟩ := bounded_residual G hf hw hn P.a_pos P.gap_pos (mul_nonneg (by norm_num) hM)
    hC (half_pos P.rate_pos) P.small P.gap (spread_of_abs_le G P.slope) P.position
  filter_upwards [D.eventually_strips_cover P F₀,D.eventually_subset_keep P.one_lt F] with n h hF
  obtain ⟨W,_,hk,hF₀⟩ := h
  refine ⟨hF,?_⟩
  rw [← hk]
  exact H (q^n) (pow_pos hq n) W hF₀

end Clipping

end Erdos101.ClockBridge11
