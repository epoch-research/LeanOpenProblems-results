import Submission.PalmTrace104
import Submission.ShadowClock104

/-! # Regular origins on a physical, bilateral rank orbit

`MarkClock.regularSet` uses *additive* error `ε * |n| + T`. In the geometry's
`ε * (|n| + L)` convention take `L = T / ε`. The Euclidean norm is not the
product max norm: two coordinate bounds cost a factor of at most two, which
the spatial normalization by `N ≥ 2` absorbs. Neither the mark count nor the
conditional slope in raw rank units is divided by `N`.
-/

namespace Erdos104.PalmTrace
open ParallelDrift OrbitWindow RawRank MeasureTheory MeasurableSpace Filter Topology
open Work5.Pointwise104

section Cost
variable {Ω : Type*} {D : Ω → Raw} {τ : Cell → Ω → Ω}

/-- Raw outgoing Manhattan cost on the original Palm clock. -/
def cost (D : Ω → Raw) (u : Ω × Fin 3) : ℝ := |obs D 0 u| + |obs D 1 u|

theorem measurable_cost [MeasurableSpace Ω] (h : RawObservable D) : Measurable (cost D) :=
  (measurable_obs h 0).abs.add (measurable_obs h 1).abs

/-- Integrability of the two coordinates follows from the single first-moment assumption. -/
theorem integrable_obs [MeasurableSpace Ω] {π : Measure (Ω × Fin 3)} (h : RawObservable D)
    (hi : Integrable (cost D) π) (j : Fin 2) : Integrable (obs D j) π := by
  apply hi.mono' (measurable_obs h j).aestronglyMeasurable
  apply ae_of_all; intro u
  rw [Real.norm_eq_abs, cost]
  fin_cases j
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- Identification with the exact integer cost charged by `OrbitWindow.bad_feet`. -/
theorem jump_eq_cost {ω : Ω} {e : Equiv.Perm (Live (D ω))} (he : MatchesRaw (D ω) e)
    (t : Live (D ω)) (hr : Rebase (D (τ t.val.1 ω)) (D ω) t.val.1) :
    (jump e t : ℝ) = cost D (rootAt τ ω t) := by
  have hr' := (next_at_root he t hr).1
  rw [jump, ← hr']; simp [cost, obs, coord]

end Cost

section Clock
variable {α : Type*} {active : Cell → Prop} {e : Equiv.Perm (V active)} {E : Equiv.Perm α}
    {L : V active → α} {φ : Fin 2 → α → ℝ}

/-- Mark membership at the original (uncompressed) time. -/
def markedTime (e : Equiv.Perm (V active)) (L : V active → α) (S : Set α) (i : Orbit e) (a : ℤ) : Prop :=
  L (clock e i a) ∈ S

open scoped Classical in
/-- A literal card of retained occurrence times in the half-open interval `[a,b)`. -/
noncomputable def visits (P : ℤ → Prop) (a b : ℤ) : ℕ := ((Finset.Ico a b).filter P).card

/-- A signed count based at the actual time `a`. Backwards it omits `a` and includes `a+n`. -/
noncomputable def countFrom (P : ℤ → Prop) (a n : ℤ) : ℤ :=
  if 0 ≤ n then (visits P a (a+n) : ℤ) else -(visits P (a+n) a : ℤ)

/-- Literal compatibility with the shell API's real-valued signed count. -/
theorem signedCount_eq (P : ℤ → Prop) (a n : ℤ) :
    ShadowClock104.signedCount P a n = (countFrom P a n : ℝ) := by
  by_cases hn : 0 ≤ n <;> simp [ShadowClock104.signedCount, ShadowClock104.markedIco, countFrom, visits, hn]

/-- Section after rebasing the physical clock, no sign restrictions. -/
theorem Trace.root_clock_add (h : Trace e E L φ) (i : Orbit e) (a n : ℤ) :
    L (clock e i (a+n)) = (E ^ n) (L (clock e i a)) := by
  rw [clock_add, h.zpow_root]

/-- The integer Palm count primitive along an orbit. Its initial value at time zero is zero. -/
noncomputable def tally (E : Equiv.Perm α) (L : V active → α) (S : Set α) (e : Equiv.Perm (V active))
    (i : Orbit e) (k : ℤ) : ℤ := signedBirkhoffSum E (S.indicator (1 : α → ℤ)) k (L i.out)

/-- Exact retained **physical** count on any half-open interval, including one crossing zero. -/
theorem Trace.tally_sub (h : Trace e E L φ) (S : Set α) (i : Orbit e) {a b : ℤ} (hab : a ≤ b) :
    tally E L S e i b - tally E L S e i a = (visits (markedTime e L S i) a b : ℤ) := by
  classical
  unfold tally visits markedTime clock
  simp_rw [h.zpow_root]
  exact signedBirkhoffSum_indicator_sub_eq_card_filter E S (L i.out) _ _ hab

/-- The signed physical count for every duration, with arbitrary integer base. -/
theorem Trace.tally_countFrom (h : Trace e E L φ) (S : Set α) (i : Orbit e) (a n : ℤ) :
    tally E L S e i (a+n) - tally E L S e i a = countFrom (markedTime e L S i) a n := by
  by_cases hn : 0 ≤ n
  · rw [countFrom, if_pos hn]; exact h.tally_sub S i (by omega)
  · rw [countFrom, if_neg hn, ← h.tally_sub S i (show a+n ≤ a by omega), neg_sub]

/-- Cast the genuine signed `[a,a+n)` cardinality to the real observable used by Birkhoff. -/
theorem Trace.countFrom_eq_sum (h : Trace e E L φ) (S : Set α) (i : Orbit e) (a n : ℤ) :
    (countFrom (markedTime e L S i) a n : ℝ) =
      signedBirkhoffSum E (S.indicator (1 : α → ℝ)) n (L (clock e i a)) := by
  rw [← h.tally_countFrom S i a n, tally, tally, add_comm a n, signedBirkhoffSum_add_sub,
    intCast_signedBirkhoffSum_indicator, clock, h.zpow_root]

/-- If the core marks are an entire site predicate (`SiteFacts.marked_eq`), this does
not count labels, shortcut steps, or accidental visits to the same point. -/
theorem markedTime_site {Ω : Type*} (τ : Cell → Ω → Ω) (ω : Ω) {S : Set (Ω × Fin 3)} {A : Set Ω}
    (hm : S = Prod.fst ⁻¹' A) (i : Orbit e) (k : ℤ) :
    markedTime e (rootAt τ ω) S i k ↔ τ (clock e i k).val.1 ω ∈ A := by rw [hm]; rfl

end Clock

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Spatial velocity in the scaled Euclidean rank plane. -/
noncomputable def scaled (N : ℕ) (v : ℝ × ℝ) : Plane := (1/(N:ℝ)) • RankParallel.toPlane v

/-- Norm estimate after scaling: a common scalar error bound controls the Euclidean one
without shrinking the clock, even at signed times shorter than the buffer. -/
private theorem scaled_error {active : Cell → Prop} {s t : V active} {v : ℝ × ℝ} {N : ℕ}
    (hN : 2 ≤ N) (m B : ℝ) (h₀ : |coord s.val.1 0 - coord t.val.1 0 - m*v.1| ≤ B)
    (h₁ : |coord s.val.1 1 - coord t.val.1 1 - m*v.2| ≤ B) :
    ‖pos N s - (pos N t + m • scaled N v)‖ ≤ B := by
  let x := coord s.val.1 0 - coord t.val.1 0 - m*v.1
  let y := coord s.val.1 1 - coord t.val.1 1 - m*v.2
  have he : pos N s - (pos N t + m • scaled N v) = (1 / (N:ℝ)) • RankParallel.toPlane (x,y) := by
    ext j; fin_cases j <;> simp [pos, scaled, RankParallel.toPlane, x, y, coord] <;> ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),RankParallel.norm_toPlane]
  have hB : 0 ≤ B := (abs_nonneg _).trans h₀
  have hs : RankParallel.speed (x,y) ≤ |x| + |y| := by
    apply (Real.sqrt_le_left (by positivity)).2
    dsimp; nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y), sq_abs x,sq_abs y]
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ (1/(N:ℝ))*(B+B) := mul_le_mul_of_nonneg_left (hs.trans (add_le_add h₀ h₁)) (by positivity)
    _ = (B+B)/(N:ℝ) := by ring
    _ ≤ B := (div_le_iff₀ (by positivity : 0 < (N:ℝ))).2 (by nlinarith [mul_nonneg hB (sub_nonneg.mpr hn)])

section Regular
variable {α : Type*} [MeasurableSpace α] {π : Measure α} {active : Cell → Prop}
    {e : Equiv.Perm (V active)} {E : α ≃ᵐ α} {L : V active → α} {φ : Fin 2 → α → ℝ}
    {U : Set α} {rot : α → α}

/-- Slopes, interpreted along the physical orbit, do not depend on its chosen time origin. -/
theorem Trace.slopes_clock (h : Trace e E.toEquiv L φ) (π : Measure α) (i : Orbit e) (a : ℤ) :
    slopes π E φ (L (clock e i a)) = slopes π E φ (L i.out) := by
  simp only [clock,h.zpow_root,slopes,MarkClock.slope_apply_zpow]

/-- Regularity of this now-fixed time gives the all-signed-time plane track at that time. -/
theorem Trace.regular_track (h : Trace e E.toEquiv L φ) (C : MarkClock.Core π E U rot)
    (i : Orbit e) (a : ℤ) {ε : ℝ} {T N : ℕ} (hN : 2 ≤ N)
    (hr : L (clock e i a) ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T) (n : ℤ) :
    ‖pos N (clock e i (a+n)) - (pos N (clock e i a) + (n:ℝ) • scaled N (slopes π E φ (L i.out)))‖
      ≤ ε * |(n:ℝ)| + T := by
  rw [← h.slopes_clock π i a]
  apply scaled_error hN
  · simpa only [slopes, MarkClock.clocks, h.clock_displacement] using hr (some 0) n
  · simpa only [slopes, MarkClock.clocks, h.clock_displacement] using hr (some 1) n

/-- The count error has exactly the same scalar bound, with **no** rank-plane rescaling. -/
theorem Trace.regular_frequency (h : Trace e E.toEquiv L φ) (C : MarkClock.Core π E U rot)
    (i : Orbit e) (a : ℤ) {ε : ℝ} {T : ℕ}
    (hr : L (clock e i a) ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T) (n : ℤ) :
    |(countFrom (markedTime e L C.marked i) a n : ℝ) - (n:ℝ)*MarkClock.slope π E (C.marked.indicator 1) (L i.out)|
      ≤ ε * |(n:ℝ)| + T := by
  rw [h.countFrom_eq_sum, clock, h.zpow_root, ← MarkClock.slope_apply_zpow π E _ a (L i.out)]
  simpa only [MarkClock.clocks, clock, h.zpow_root] using hr none n

/-- Both-end limiting frequencies for the actual retained count, not just its Palm surrogate. -/
theorem Trace.countFrom_limits (h : Trace e E.toEquiv L φ) (S : Set α) (i : Orbit e) (a : ℤ)
    (hc : Limits π E (S.indicator 1) (L (clock e i a))) :
    ∀ l ∈ ({atTop,atBot} : Set (Filter ℤ)),
      Tendsto (fun n : ℤ => (countFrom (markedTime e L S i) a n : ℝ) / (n:ℝ)) l
        (𝓝 (MarkClock.slope π E (S.indicator 1) (L i.out))) := by
  intro l hl
  have H := hc l hl
  simpa only [h.countFrom_eq_sum,clock,h.zpow_root,MarkClock.slope_apply_zpow] using H

/-- Positive frequency forces an actual retained mark on the physical orbit. In particular
one need not assume that `U` contains the entire orbit, or even this particular time. -/
theorem Trace.exists_mark_of_frequency (h : Trace e E.toEquiv L φ) (S : Set α) (i : Orbit e) (a : ℤ)
    (hc : Limits π E (S.indicator 1) (L (clock e i a)))
    (hpos : 0 < MarkClock.slope π E (S.indicator 1) (L i.out)) :
    ∃ b, markedTime e L S i b := by
  classical
  by_contra! hn
  have hz (n : ℤ) : countFrom (markedTime e L S i) a n = 0 := by simp [countFrom,visits,hn]
  have hh := h.countFrom_limits S i a hc atTop (by simp)
  simp only [hz,Int.cast_zero,zero_div] at hh
  exact hpos.ne (tendsto_nhds_unique tendsto_const_nhds hh)

/-- The cutoff at an active marked site gives the speed bound at each of its physical
slots via `Rebase.rate`, not via an unproved covariance of conditional expectations. -/
theorem speed_on_cut {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Raw} {τ : Cell → Ω → Ω}
    {ω : Ω} {π : Measure (Ω × Fin 3)} {E : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)}
    {N : ℕ} {U : Set (Ω × Fin 3)} {φ : Fin 2 → Ω × Fin 3 → ℝ}
    (hU : ∀ u ∈ U, RankParallel.Cut N (fun i => (D u.1).rate (0,i)))
    (hcov : ∀ q, Rebase (D (τ q ω)) (D ω) q)
    (hrate : ∀ t : Live (D ω), (D ω).rate t.val = slopes π E φ (rootAt τ ω t))
    (t : Live (D ω)) (ht : rootAt τ ω t ∈ U) :
    1/(N:ℝ) ≤ RankParallel.speed (slopes π E φ (rootAt τ ω t)) ∧
      RankParallel.speed (slopes π E φ (rootAt τ ω t)) ≤ N := by
  rw [← hrate t]
  have he : (D (τ t.val.1 ω)).rate (0,t.val.2) = (D ω).rate t.val := by
    simpa [move] using (hcov t.val.1).rate (0,t.val.2)
  rw [← he]; exact (hU _ ht).1 t.val.2

/-- Speed bounds at one eligible mark propagate to every kept clock with positive
frequency. A regularity event at the current (near-foot) time is *not* a cutoff test. -/
theorem Trace.speed_inherited (h : Trace e E.toEquiv L φ) (C : MarkClock.Core π E U rot)
    (i : Orbit e) (a : ℤ) {N : ℕ} (hc : Limits π E (C.marked.indicator 1) (L (clock e i a)))
    (hf : C.threshold ≤ MarkClock.slope π E (C.marked.indicator 1) (L (clock e i a)))
    (hcut : ∀ t, L t ∈ U → 1 / (N:ℝ) ≤ RankParallel.speed (slopes π E φ (L t)) ∧
      RankParallel.speed (slopes π E φ (L t)) ≤ N) :
    1/(N:ℝ) ≤ RankParallel.speed (slopes π E φ (L i.out)) ∧
      RankParallel.speed (slopes π E φ (L i.out)) ≤ N := by
  have hfreq : 0 < MarkClock.slope π E (C.marked.indicator 1) (L i.out) := by
    simpa only [clock, h.zpow_root, MarkClock.slope_apply_zpow] using C.threshold_pos.trans_le hf
  obtain ⟨b,hb⟩ := h.exists_mark_of_frequency C.marked i a hc hfreq
  change L (clock e i b) ∈ C.marked at hb
  rw [C.marked_def] at hb
  simpa only [h.slopes_clock π i b] using hcut (clock e i b) hb.1

/-- Unit direction in rank coordinates; independent of the common positive spatial scale. -/
noncomputable def direction (v : ℝ × ℝ) : Plane := ‖RankParallel.toPlane v‖⁻¹ • RankParallel.toPlane v

/-- Speed in the scaled rank plane, not the rate in `RawRank.Raw.rate`. -/
noncomputable def scaledSpeed (N : ℕ) (v : ℝ × ℝ) : ℝ := RankParallel.speed v / N

/-- The geometry-ready estimates at a regular time, with *one* error and length parameter.
`F` is an integer primitive; its difference over arbitrary intervals counts actual marks.
This is local at the regular root and asserts nothing about where such a root lies. -/
structure RegularAt (X : ℤ → Plane) (P : ℤ → Prop) (a : ℤ) (u : Plane) (d freq ε B : ℝ) : Prop where
  track : ShadowClock104.Tracks X a u d ε B
  frequency : ShadowClock104.SignedFrequency P a freq ε B
  primitive : ∃ F : ℤ → ℤ, (∀ l r, l ≤ r → F r - F l = (visits P l r : ℤ)) ∧
    ∀ n : ℤ, |((F (a+n) - F a : ℤ) : ℝ) - (n:ℝ)*freq| ≤ ε * (|(n:ℝ)| + B)

/-- A regular kept physical root inherits its speed cutoff from a genuine retained time.
For a cutoff `N ≥ 2`, speed is in `[1/N²,1]`, frequency is at least the *original*
threshold, and tracking and counting use the same length buffer `T/ε`. -/
theorem Trace.regularAt (h : Trace e E.toEquiv L φ) (C : MarkClock.Core π E U rot)
    (i : Orbit e) (a : ℤ) {ε : ℝ} (hε : 0 < ε) {T N : ℕ} (hN : 2 ≤ N)
    (hr : L (clock e i a) ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T)
    (hc : Limits π E (C.marked.indicator 1) (L (clock e i a)))
    (hf : C.threshold ≤ MarkClock.slope π E (C.marked.indicator 1) (L (clock e i a)))
    (hcut : ∀ t, L t ∈ U → 1 / (N:ℝ) ≤ RankParallel.speed (slopes π E φ (L t)) ∧
      RankParallel.speed (slopes π E φ (L t)) ≤ N) :
    let v := slopes π E φ (L i.out)
    let fr := MarkClock.slope π E (C.marked.indicator 1) (L i.out)
    ‖direction v‖ = 1 ∧ 1/(N:ℝ)^2 ≤ scaledSpeed N v ∧ scaledSpeed N v ≤ 1 ∧ C.threshold ≤ fr ∧
      RegularAt (fun k => pos N (clock e i k)) (markedTime e L C.marked i) a (direction v) (scaledSpeed N v)
        fr ε ((T:ℝ)/ε) := by
  intro v fr
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hlo,hhi⟩ := h.speed_inherited C i a hc hf hcut
  have hv : 0 < RankParallel.speed v := (one_div_pos.mpr hn).trans_le hlo
  have hunit : ‖direction v‖ = 1 := by
    rw [direction, norm_smul, Real.norm_eq_abs, RankParallel.norm_toPlane,
      abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  have hsc : scaledSpeed N v • direction v = scaled N v := by
    rw [scaledSpeed,direction,RankParallel.norm_toPlane,smul_smul,scaled]
    congr 1; field_simp [hv.ne']
  have hb (n : ℤ) : ε * (|(n:ℝ)| + (T:ℝ)/ε) = ε*|(n:ℝ)|+T := by
    rw [mul_add,mul_div_cancel₀ _ hε.ne']
  have hfr : C.threshold ≤ fr := by
    simpa only [fr,clock,h.zpow_root,MarkClock.slope_apply_zpow] using hf
  refine ⟨hunit, ?_, (div_le_one hn).2 hhi,hfr, ?_⟩
  · dsimp only [scaledSpeed]; simpa only [pow_two, ← div_div] using (div_le_div_of_nonneg_right hlo hn.le)
  · constructor
    · intro n; rw [← smul_smul, hsc, hb]; exact h.regular_track C i a hN hr n
    · intro n; rw [signedCount_eq, mul_comm fr, hb]; exact h.regular_frequency C i a hr n
    · refine ⟨tally E.toEquiv L C.marked e i,fun _ _ hab => h.tally_sub C.marked i hab,fun n => ?_⟩
      rw [h.tally_countFrom,hb]; exact h.regular_frequency C i a hr n

/-- All input properties used at a good origin lift at once from the actual MarkClock
law. The lower frequency bound is only claimed on kept positions. -/
theorem ae_core_ready {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → Raw} {τ : Cell → Ω → Ω}
    {E : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)} {π : Measure (Ω × Fin 3)} [IsFiniteMeasure π]
    {φ : Fin 2 → Ω × Fin 3 → ℝ} {U : Set (Ω × Fin 3)} {rot : (Ω × Fin 3) → Ω × Fin 3}
    (C : MarkClock.Core π E U rot)
    (hE : MeasurePreserving E π π) (hi : ∀ j, Integrable (φ j) π) {ε : ℝ} (hε : 0 < ε)
    (hπ : ae π = ae (DiscretePalm.palm μ (fun _ : Fin 3 => {ω | 0 ∈ (D ω).active})))
    (hA : MeasurableSet {ω | 0 ∈ (D ω).active}) (hτ : ∀ q, MeasurePreserving (τ q) μ μ)
    (hr : ∀ q, ∀ᵐ ω ∂μ, Rebase (D (τ q ω)) (D ω) q) :
    ∀ᵐ ω ∂μ, ∀ t : Live (D ω), let u := rootAt τ ω t
      (∃ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T) ∧
      Limits π E (C.marked.indicator 1) u ∧
      (u ∈ C.kept → C.threshold ≤ MarkClock.slope π E (C.marked.indicator 1) u) := by
  have hi' : Integrable (C.marked.indicator (1 : Ω × Fin 3 → ℝ)) π := (integrable_const (1 : ℝ)).indicator C.marked_meas
  exact ae_all_live hπ hA hτ hr <| (MarkClock.ae_exists_regular π E hE (MarkClock.clocks C φ)
    (fun | none => hi' | some j => hi j) hε).and ((ae_limits hE hi').and C.frequency_lower)

/-- Keptness is independent of the representative time. This uses the *exact*
forward-invariant sigma algebra in `C.kept_invariant`, not invariance of the cut. -/
theorem Trace.kept_clock (h : Trace e E.toEquiv L φ) (C : MarkClock.Core π E U rot) (i : Orbit e) (a : ℤ) :
    L (clock e i a) ∈ C.kept ↔ L i.out ∈ C.kept := by
  have hh : Function.Periodic (fun k : ℤ => L (clock e i k) ∈ C.kept) 1 := by
    intro k; dsimp only
    rw [clock_succ, ← h.arrow]
    exact propext (Set.ext_iff.mp (measurableSet_invariants.mp C.kept_invariant).2 (L (clock e i k)))
  simpa [clock] using Iff.of_eq (hh.int_mul_eq a)

end Regular

/-- **Area-sample endpoint.** Start with an arbitrary already-peeled mark core of the
raw-rates cut. On one area-conull event, for *any* actual permutation of the raw active
slots and *any* kept orbit, *every* time passing the fixed Palm regularity test gives
plane tracking and retained frequencies. In particular the time can be chosen after the
sample, near a minimizing foot. Existence of a regular point near a foot is not assumed
or asserted. Take `htr` from `ae_trace` or `ae_trace_of_recentered` for `φ := obs D`,
or from the tile adapter with the original tilewise Palm observable. -/
theorem ae_kept_regular {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → Raw} {τ : Cell → Ω → Ω}
    {E : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)} {π : Measure (Ω × Fin 3)} [IsFiniteMeasure π]
    {φ : Fin 2 → Ω × Fin 3 → ℝ} {U : Set (Ω × Fin 3)} {rot : (Ω × Fin 3) → Ω × Fin 3}
    (C : MarkClock.Core π E U rot)
    {N : ℕ} (hN : 2 ≤ N) (hU : ∀ u ∈ U, RankParallel.Cut N (fun i => (D u.1).rate (0,i)))
    (hE : MeasurePreserving E π π) (hi : ∀ j, Integrable (φ j) π) {ε : ℝ} (hε : 0 < ε)
    (hπ : ae π = ae (DiscretePalm.palm μ (fun _ : Fin 3 => {ω | 0 ∈ (D ω).active})))
    (hA : MeasurableSet {ω | 0 ∈ (D ω).active}) (hτ : ∀ q, MeasurePreserving (τ q) μ μ)
    (hr : ∀ q, ∀ᵐ ω ∂μ, Rebase (D (τ q ω)) (D ω) q)
    (htr : ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e →
      Trace e E.toEquiv (rootAt τ ω) φ) :
    ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e → ∀ i : Orbit e,
      rootAt τ ω i.out ∈ C.kept → ∀ a : ℤ,
        let u := rootAt τ ω (clock e i a)
        let v := (D ω).rate i.out.val
        let fr := MarkClock.slope π E (C.marked.indicator 1) (rootAt τ ω i.out)
        let P := markedTime e (rootAt τ ω) C.marked i
        (∀ l ∈ ({atTop,atBot} : Set (Filter ℤ)), Tendsto (fun n : ℤ => (countFrom P a n : ℝ) / (n:ℝ)) l (𝓝 fr)) ∧
        (∃ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T) ∧
        ∀ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T →
          ‖direction v‖ = 1 ∧ 1/(N:ℝ)^2 ≤ scaledSpeed N v ∧ scaledSpeed N v ≤ 1 ∧ C.threshold ≤ fr ∧
          RegularAt (fun k => pos N (clock e i k)) P a (direction v) (scaledSpeed N v) fr ε ((T:ℝ)/ε) := by
  have hready := ae_core_ready C hE hi hε hπ hA hτ hr
  have hc := ae_all_live hπ hA hτ hr (ae_all_iff.mpr fun j => ae_limits hE (hi j))
  filter_upwards [htr, hready, hc, ae_all_iff.mpr hr] with ω ht hrd hl hcov e he i hk a
  let H := ht e he
  have hv (t : Live (D ω)) := (D ω).rate_eq (H.drifts he t (hl t))
  obtain ⟨hT,hlim,hfr⟩ := hrd (clock e i a)
  refine ⟨H.countFrom_limits _ i a hlim,hT,fun T hreg => ?_⟩
  rw [hv i.out]
  exact H.regularAt C i a hε hN hreg hlim (hfr ((H.kept_clock C i a).2 hk)) (speed_on_cut hU hcov hv)

end Erdos104.PalmTrace
