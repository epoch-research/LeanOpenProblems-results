import Submission.CompressedNet
import Submission.RunChunks

/-!
# Pointwise overlap of windows in a compressed net

An annular window represents a whole isolated run, not one copy per level of the
run. At a query `y`, `guard_level` supplies one test level in each window that
contains `y`. At those levels the distance to the *same original sample* lies in
a fixed dyadic band. Disjointness of the closed spans at a pivot then gives
multiplicity one per (guard level, pivot). `isolated_annular_ply` gives the resulting
pointwise bound, and `partition_annular_ply` applies it directly to a run partition.
For ball windows, `crowded_ball_ply` instead uses a given multiplicity cap per state.
-/

noncomputable section
namespace Erdos104.IsolatedPly

open Finset Metric CompressedNet

variable {X W : Type*} [MetricSpace X]

/-- The closed annular inclusion test for the whole span `[lo, hi]`. -/
abbrev runAnnulus (p : X) (r b L : ℝ) (lo hi : ℕ) : Set X :=
  {y | b * scale r lo ≤ L * dist y p ∧ dist y p ≤ (3 * b * L) * scale r hi}

@[simp] theorem mem_runAnnulus {p y : X} {r b L : ℝ} {lo hi : ℕ} :
    y ∈ runAnnulus p r b L lo hi ↔
      b * scale r lo ≤ L * dist y p ∧ dist y p ≤ (3 * b * L) * scale r hi := Iff.rfl

/-- The records whose run windows contain the query, counted as records even if some
pivots coincide. -/
def annularHits (G : Finset W) (p : W → X) (lo hi : W → ℕ) (r b L : ℝ) (y : X) : Finset W :=
  G.filter fun w => y ∈ runAnnulus (p w) r b L (lo w) (hi w)

@[simp] theorem mem_annularHits {G : Finset W} {p : W → X} {lo hi : W → ℕ} {r b L : ℝ} {y : X}
    {w : W} : w ∈ annularHits G p lo hi r b L y ↔ w ∈ G ∧ y ∈ runAnnulus (p w) r b L (lo w) (hi w) :=
  mem_filter

/-- At an isolated guarded level, the nearest-sample distance is comparable to the
scale of the guard. The nearest sample cannot be on the far side of `isolated_gap`:
its distance to the pivot is at most twice the query-to-pivot distance. -/
theorem isolated_guard_band (S : Finset X) (hS : S.Nonempty) (N : ℕ → Finset X)
    {r b L B : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hb : 10 * L ≤ b) (hB : 20 * b * L + 2 ≤ B)
    {j : ℕ} {p y : X} (hNS : N j ⊆ S)
    (cov : ∀ s ∈ S, ∃ q ∈ N j, dist s q ≤ 2 * scale r j)
    (hp : p ∈ N j) (hi : p ∉ crowded N r B j)
    (lower : b * scale r j ≤ L * dist y p) (upper : dist y p ≤ (3 * b * L) * scale r j) :
    b / (2 * L) * scale r j ≤ infDist y (S : Set X) ∧
      infDist y (S : Set X) ≤ (3 * b * L) * scale r j := by
  have ht := (scale_pos hr j).le
  have hL' : 0 < L := by linarith
  have hb' : 0 < b := by linarith
  have hδp : infDist y (S : Set X) ≤ dist y p := infDist_le_dist_of_mem (hNS hp)
  refine ⟨?_, hδp.trans upper⟩
  obtain ⟨s, hs, hδ⟩ := S.finite_toSet.isCompact.exists_infDist_eq_dist hS.to_set y
  have hps : dist p s ≤ 2 * scale r j := by
    rcases isolated_gap S N cov hp hi s hs with hn | hf
    · exact hn
    · have h6 : 6 * b * L ≤ B - 2 := by linarith only [hB, mul_pos hb' hL']
      have hfar := mul_le_mul_of_nonneg_right h6 ht
      have htri := dist_triangle p y s
      rw [dist_comm p y, ← hδ] at htri
      linarith only [hf, hfar, htri, upper, hδp]
  have hd : dist y p ≤ infDist y (S : Set X) + 2 * scale r j := by
    rw [hδ]
    rw [dist_comm p s] at hps
    exact (dist_triangle y s p).trans (add_le_add le_rfl hps)
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 2 * L by positivity)]
  have h4 : 4 * L ≤ b := by linarith only [hL, hb]
  linarith only [lower, mul_le_mul_of_nonneg_right h4 ht, mul_le_mul_of_nonneg_left hd hL'.le]

section Runs

variable (S : Finset X) (hS : S.Nonempty) (N : ℕ → Finset X)
    {r b L B : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hb : 10 * L ≤ b) (hB : 20 * b * L + 2 ≤ B)
    (hNS : ∀ j, N j ⊆ S) (cov : ∀ j, ∀ s ∈ S, ∃ q ∈ N j, dist s q ≤ 2 * scale r j)
include hS hr hL hb hB hNS cov

/-- A hit on an isolated span admits a one-level guard, simultaneously for the
annular test and for the query's distance to the original sample. -/
theorem exists_isolated_guard {p y : X} {lo hi : ℕ} (hle : lo ≤ hi)
    (run : ∀ j ∈ Icc lo hi, p ∈ N j ∧ p ∉ crowded N r B j)
    (hy : y ∈ runAnnulus p r b L lo hi) :
    ∃ j ∈ Icc lo hi, y ∈ runAnnulus p r b L j j ∧
      infDist y (S : Set X) ∈ Set.Icc (b / (2 * L) * scale r j) ((3 * b * L) * scale r j) := by
  obtain ⟨j, hjl, hjh, h₁, h₂⟩ := guard_level hr (by linarith : 0 < b) hL hle hy.1 hy.2
  have hj := mem_Icc.mpr ⟨hjl, hjh⟩
  obtain ⟨hp, hi⟩ := run j hj
  exact ⟨j, hj, ⟨h₁, h₂⟩, isolated_guard_band S hS N hr hL hb hB (hNS j) (cov j) hp hi h₁ h₂⟩

/-- No extra assumption that `y` is off the sample (or unequal to its pivot) is needed. -/
theorem positive_of_mem_isolated_annulus {p y : X} {lo hi : ℕ} (hle : lo ≤ hi)
    (run : ∀ j ∈ Icc lo hi, p ∈ N j ∧ p ∉ crowded N r B j)
    (hy : y ∈ runAnnulus p r b L lo hi) : 0 < infDist y (S : Set X) ∧ 0 < dist y p := by
  obtain ⟨j, hj, _, hband⟩ := exists_isolated_guard S hS N hr hL hb hB hNS cov hle run hy
  have ha : 0 < b / (2 * L) := div_pos (by linarith) (by linarith)
  have hδ := (mul_pos ha (scale_pos hr j)).trans_le hband.1
  exact ⟨hδ, hδ.trans_le (infDist_le_dist_of_mem (hNS j (run j hj).1))⟩

/-- **Isolated-annulus ply.** Distinct runs at the same pivot may occur arbitrarily
many times, provided their full closed level spans are disjoint. Given the all-level
run hypotheses, only `N j ⊆ S`, covering and separation are needed of the net. -/
theorem isolated_annular_ply [DecidableEq X]
    (sep : ∀ j p, p ∈ N j → ∀ q ∈ N j, p ≠ q → scale r j < dist p q)
    {h M : ℕ} (hh : 12 * L ^ 2 ≤ (2 : ℝ) ^ h) (pack : Packs X (3 * b * L) M)
    (G : Finset W) (p : W → X) (lo hi : W → ℕ) (hle : ∀ w ∈ G, lo w ≤ hi w)
    (run : ∀ w ∈ G, ∀ j ∈ Icc (lo w) (hi w), p w ∈ N j ∧ p w ∉ crowded N r B j)
    (spans : ∀ u ∈ G, ∀ v ∈ G, p u = p v → u ≠ v → Disjoint (Icc (lo u) (hi u)) (Icc (lo v) (hi v)))
    (y : X) : (annularHits G p lo hi r b L y).card ≤ M * (h + 1) := by
  classical
  let U := annularHits G p lo hi r b L y
  have sub : U ⊆ G := fun _ hw => (mem_annularHits.mp hw).1
  choose! level hspan hwin hband using fun w (hw : w ∈ U) =>
    exists_isolated_guard S hS N hr hL hb hB hNS cov (hle w (sub hw)) (run w (sub hw))
      (mem_annularHits.mp hw).2
  have hnet (w) (hw : w ∈ U) : p w ∈ N (level w) := (run w (sub hw) _ (hspan w hw)).1
  have hmult (u) (hu : u ∈ U) : (U.filter fun v => level v = level u ∧ p v = p u).card ≤ 1 := by
    rw [← card_singleton u]
    apply card_le_card
    intro v hv
    obtain ⟨hvU, hj, hp⟩ := mem_filter.mp hv
    apply mem_singleton.mpr
    by_contra hne
    exact disjoint_left.mp (spans v (sub hvU) u (sub hu) hp hne) (hspan v hvU)
      (by simpa only [hj] using hspan u hu)
  have hb' : 0 < b := by linarith only [hL, hb]
  have hden : 0 < 2 * L := by linarith only [hL]
  have hwidth : 3 * b * L ≤ b / (2 * L) * 2 ^ h := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have h6 : 6 * L ^ 2 ≤ (2 : ℝ) ^ h := by linarith only [hh, sq_nonneg L]
    linarith only [mul_le_mul_of_nonneg_left h6 hb'.le]
  have count := band_count U level p y hr (div_pos hb' hden) hwidth
    (fun w hw => (hband w hw).1) (fun w hw => (hband w hw).2)
    (fun w hw => by simpa only [dist_comm (p w) y] using (hwin w hw).2)
    (fun u hu v hv hj => sep _ _ (hnet u hu) _ (by rw [hj]; exact hnet v hv)) pack hmult
  simpa only [Nat.one_mul] using count

end Runs

/-- Direct specialization to `RunChunks.IsPartition` on a nested net. The pivot is
known to be in the net at occupied levels; its membership at the upper endpoint
suffices by nesting. Marking every crowded state as a break certifies isolation on
the *entire* span, including levels with no assigned point. -/
theorem partition_annular_ply [DecidableEq X] {T : Type*}
    (S : Finset X) (hS : S.Nonempty) (N : ℕ → Finset X) (hN₀ : N 0 ⊆ S) (nested : Antitone N)
    {r b L B : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hb : 10 * L ≤ b) (hB : 20 * b * L + 2 ≤ B)
    (cov : ∀ j, ∀ s ∈ S, ∃ q ∈ N j, dist s q ≤ 2 * scale r j)
    (sep : ∀ j p, p ∈ N j → ∀ q ∈ N j, p ≠ q → scale r j < dist p q)
    {h M : ℕ} (hh : 12 * L ^ 2 ≤ (2 : ℝ) ^ h) (pack : Packs X (3 * b * L) M)
    {U : Finset T} {pivot : T → X} {level : T → ℕ} {C : X → Finset ℕ} {m k A : ℕ}
    {G : Finset (X × ℕ)} {chunk : X × ℕ → Finset T} {lo hi : X × ℕ → ℕ}
    (part : RunChunks.IsPartition U S pivot level C m k A G chunk lo hi)
    (active : ∀ x ∈ U, pivot x ∈ N (level x))
    (cut : ∀ p ∈ S, ∀ j < m, p ∈ crowded N r B j → j ∈ C p) (y : X) :
    (annularHits G Prod.fst lo hi r b L y).card ≤ M * (h + 1) := by
  apply isolated_annular_ply S hS N hr hL hb hB (fun j => (nested (Nat.zero_le j)).trans hN₀)
    cov sep hh pack G Prod.fst lo hi (fun _ hg => part.lo_le_hi hg) ?_
    (fun _ hu _ hv => part.spans_disjoint hu hv) y
  intro g hg j hj
  obtain ⟨x, hx, hxj⟩ := mem_image.mp (part.endpoints g hg).2
  obtain ⟨hxU, _, hkey⟩ := (part.mem_chunk g x).mp hx
  have hxp : pivot x = g.1 := congrArg Prod.fst hkey
  have hp : g.1 ∈ N (hi g) := by simpa only [hxp, hxj] using active x hxU
  have hjh := (mem_Icc.mp hj).2
  refine ⟨nested hjh hp, fun hc => ?_⟩
  exact disjoint_left.mp (part.break_free g hg) hj
    (cut g.1 (part.pivot_mem g hg) j (hjh.trans_lt (part.hi_lt g hg)) hc)

/-- Testing a ball about the record center `z` enlarges both the sample-distance
band and the packing radius by `L * t`. -/
theorem ball_query_band {S : Finset X} {p z y : X} {b L t : ℝ}
    (hpz : dist p z ≤ (3 * b) * t)
    (hz : infDist z (S : Set X) ∈ Set.Icc (b * t) ((3 * b) * t)) (hy : dist y z ≤ L * t) :
    infDist y (S : Set X) ∈ Set.Icc ((b - L) * t) ((3 * b + L) * t) ∧
      dist p y ≤ (3 * b + L) * t := by
  have hzy := infDist_le_infDist_add_dist (s := (S : Set X)) (x := z) (y := y)
  rw [dist_comm z y] at hzy
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith only [hz.1, hzy, hy]
  · linarith only [hz.2, infDist_le_infDist_add_dist (s := (S : Set X)) (x := y) (y := z), hy]
  · have htri := dist_triangle p z y
    rw [dist_comm z y] at htri
    linarith only [hpz, htri, hy]

/-- **Crowded-ball ply.** A ball record may share a pivot and a level with other
records; `cap` is on all records, before testing the query. No separation between
record centers and no injectivity of the center map are required. -/
theorem crowded_ball_ply [DecidableEq X] (S : Finset X) (N : ℕ → Finset X)
    {r b L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (hb : 10 * L ≤ b)
    (sep : ∀ j p, p ∈ N j → ∀ q ∈ N j, p ≠ q → scale r j < dist p q)
    {h M A : ℕ} (hh : 12 * L ^ 2 ≤ (2 : ℝ) ^ h) (pack : Packs X (3 * b + L) M)
    (U : Finset W) (level : W → ℕ) (p z : W → X)
    (active : ∀ u ∈ U, p u ∈ N (level u))
    (center : ∀ u ∈ U, dist (p u) (z u) ≤ (3 * b) * scale r (level u))
    (sample : ∀ u ∈ U, infDist (z u) (S : Set X) ∈
      Set.Icc (b * scale r (level u)) ((3 * b) * scale r (level u)))
    (cap : ∀ u ∈ U, (U.filter fun v => level v = level u ∧ p v = p u).card ≤ A) (y : X) :
    (U.filter fun u => dist y (z u) ≤ L * scale r (level u)).card ≤ M * A * (h + 1) := by
  classical
  let V := U.filter fun u => dist y (z u) ≤ L * scale r (level u)
  have sub : V ⊆ U := filter_subset _ _
  have data (w) (hw : w ∈ V) := ball_query_band (center w (sub hw)) (sample w (sub hw))
    (mem_filter.mp hw).2
  have ha : 0 < b - L := by linarith only [hL, hb]
  have h4 : 4 ≤ (2 : ℝ) ^ h := (show 4 ≤ 12 * L ^ 2 by linarith only [hL, sq_nonneg (L - 1)]).trans hh
  have hwidth : 3 * b + L ≤ (b - L) * 2 ^ h :=
    (show 3 * b + L ≤ (b - L) * 4 by linarith only [hL, hb]).trans (mul_le_mul_of_nonneg_left h4 ha.le)
  have count := band_count V level p y hr ha hwidth
    (fun w hw => (data w hw).1.1) (fun w hw => (data w hw).1.2) (fun w hw => (data w hw).2)
    (fun u hu v hv hj => sep _ _ (active u (sub hu)) _ (by rw [hj]; exact active v (sub hv))) pack
    (fun u hu => (card_le_card (filter_subset_filter _ sub)).trans (cap u (sub hu)))
  simpa only [Nat.mul_comm A M] using count

end Erdos104.IsolatedPly
