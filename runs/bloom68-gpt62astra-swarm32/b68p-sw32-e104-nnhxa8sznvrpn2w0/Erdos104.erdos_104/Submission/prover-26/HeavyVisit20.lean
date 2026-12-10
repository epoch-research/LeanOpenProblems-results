import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-!
# Heavy visits of word labels to boxes

An event has a word and a query; the box is a function of the query. Distinct
queries at a word are counted in its *actual* trace, not on a supporting curve.
A light visit costs at most `H0` distinct queries. Every heavy visit to a box
contains an `H0`-element subset of its local queries, and each such subset can
occur for at most `L` words. Multiplicity of the underlying events is charged
separately, once, by `M`. No ambient type need be finite.
-/

noncomputable section
namespace Erdos104.HeavyVisit20
open Finset Filter

/-- Keep the original event labels, including any extra witnesses. -/
structure Hits (E W Z : Type*) where
  events : Finset E
  word : E → W
  query : E → Z

namespace Hits
variable {E W Z B : Type*} (I : Hits E W Z)

open Classical in
/-- Occurring word labels. -/
def words : Finset W := I.events.image I.word

open Classical in
/-- Distinct queries with at least one actual event of `w`. -/
def trace (w : W) : Finset Z := (I.events.filter fun e => I.word e = w).image I.query

@[simp] theorem mem_trace {w : W} {z : Z} :
    z ∈ I.trace w ↔ ∃ e ∈ I.events, I.word e = w ∧ I.query e = z := by
  classical
  simp [trace, and_assoc]

open Classical in
/-- Occupied boxes, without repetitions. -/
def boxes (box : Z → B) : Finset B := (I.events.image I.query).image box

open Classical in
/-- Distinct occurring queries in this box (across all words). -/
def localQueries (box : Z → B) (s : B) : Finset Z :=
  (I.events.image I.query).filter fun z => box z = s

open Classical in
/-- The distinct occurring queries of this word in this box. -/
def cell (box : Z → B) (w : W) (s : B) : Finset Z := (I.trace w).filter fun z => box z = s

open Classical in
/-- Words having actual events at **all** members of `T`. -/
def commonWords (T : Finset Z) : Finset W := I.words.filter fun w => T ⊆ I.trace w

@[simp] theorem mem_commonWords {w : W} {T : Finset Z} :
    w ∈ I.commonWords T ↔ w ∈ I.words ∧ T ⊆ I.trace w := by
  classical
  exact mem_filter

open Classical in
/-- The event-image form of the per-word visit count. -/
theorem image_box_trace (box : Z → B) (w : W) :
    (I.trace w).image box =
      (I.events.filter fun e => I.word e = w).image (fun e => box (I.query e)) :=
  image_image ..

open Classical in
theorem boxes_eq_image (box : Z → B) : I.boxes box = I.events.image (fun e => box (I.query e)) :=
  image_image ..

open Classical in
private theorem trace_subset (w : W) : I.trace w ⊆ I.events.image I.query :=
  image_subset_image (filter_subset ..)

private theorem cell_subset (box : Z → B) (w : W) (s : B) :
    I.cell box w s ⊆ I.localQueries box s := by
  classical
  exact filter_subset_filter _ (I.trace_subset w)

open Classical in
/-- Finite local hypotheses. The multiplicity is per `(word, query)`, the visit
count is per word, and the common-word count is per **fixed subset** of local
queries, not per hit, per geometric support, or per arbitrary list with repeats. -/
structure Bounds (box : Z → B) (M H0 L U V : ℕ) : Prop where
  mult_le : ∀ w z, (I.events.filter fun e => I.word e = w ∧ I.query e = z).card ≤ M
  local_le : ∀ s ∈ I.boxes box, (I.localQueries box s).card ≤ U
  visits_le : ∀ w ∈ I.words, ((I.trace w).image box).card ≤ V
  common_le : ∀ s ∈ I.boxes box, ∀ T ⊆ I.localQueries box s,
    T.card = H0 → (I.commonWords T).card ≤ L

variable {I} {box : Z → B} {M H0 L U V : ℕ}

open Classical in
/-- Charge the original (possibly repeated) hit labels to distinct query rows. -/
theorem events_le_mul_sum_trace
    (hm : ∀ w z, (I.events.filter fun e => I.word e = w ∧ I.query e = z).card ≤ M) :
    I.events.card ≤ M * ∑ w ∈ I.words, (I.trace w).card := by
  calc
    I.events.card = ∑ w ∈ I.words, (I.events.filter fun e => I.word e = w).card :=
      card_eq_sum_card_image I.word I.events
    _ ≤ ∑ w ∈ I.words, M * (I.trace w).card := by
      refine sum_le_sum fun w _ => card_le_mul_card_image (f := I.query) _ M fun z _ => ?_
      simpa only [filter_filter] using hm w z
    _ = _ := (mul_sum ..).symm

open Classical in
/-- At most `L * choose (number of local queries) H0` heavy words in one box. -/
theorem heavyWords_card_le {s : B}
    (hc : ∀ T ⊆ I.localQueries box s, T.card = H0 → (I.commonWords T).card ≤ L) :
    (I.words.filter fun w => H0 ≤ (I.cell box w s).card).card ≤
      L * (I.localQueries box s).card.choose H0 := by
  let ts := (I.localQueries box s).powersetCard H0
  have cover : (I.words.filter fun w => H0 ≤ (I.cell box w s).card) ⊆ ts.biUnion I.commonWords := by
    intro w hw
    obtain ⟨hw, hr⟩ := mem_filter.mp hw
    obtain ⟨T, hT, hn⟩ := exists_subset_card_eq hr
    exact mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨hT.trans (I.cell_subset ..), hn⟩,
      (I.mem_commonWords).mpr ⟨hw, hT.trans (filter_subset ..)⟩⟩
  calc
    _ ≤ (ts.biUnion I.commonWords).card := card_le_card cover
    _ ≤ ts.card * L := ts.card_biUnion_le_card_mul _ _ fun T hT =>
      hc T (mem_powersetCard.mp hT).1 (mem_powersetCard.mp hT).2
    _ = _ := by simp [ts, mul_comm]

/-- Sharp finite-subset count. The two terms charge light visits by word and
heavy visits by box, respectively. `H0`, `M`, `L`, and all budgets may be zero. -/
theorem card_le_choose (h : I.Bounds box M H0 L U V) :
    I.events.card ≤ M * (V * I.words.card * H0 + L * U.choose H0 * U * (I.boxes box).card) := by
  classical
  let light (w : W) (s : B) := if s ∈ (I.trace w).image box then H0 else 0
  let heavy (w : W) (s : B) := if H0 ≤ (I.cell box w s).card then U else 0
  have pay (w : W) (s : B) (hs : s ∈ I.boxes box) :
      (I.cell box w s).card ≤ light w s + heavy w s := by
    by_cases rich : H0 ≤ (I.cell box w s).card
    · have hcap := (card_le_card (I.cell_subset box w s)).trans (h.local_le s hs)
      simpa only [heavy, if_pos rich] using hcap.trans (Nat.le_add_left U (light w s))
    · by_cases occ : s ∈ (I.trace w).image box
      · simp only [light, heavy, if_pos occ, if_neg rich, add_zero]; omega
      · have emp : I.cell box w s = ∅ := filter_eq_empty_iff.mpr fun z hz hz' =>
          occ (mem_image.mpr ⟨z, hz, hz'⟩)
        simp [emp]
  have light_row (w : W) (hw : w ∈ I.words) : (∑ s ∈ I.boxes box, light w s) ≤ V * H0 := by
    simp only [light, ← sum_filter, sum_const, nsmul_eq_mul]
    apply Nat.mul_le_mul_right _
    exact (card_le_card (fun _ ha => (mem_filter.mp ha).2)).trans (h.visits_le w hw)
  have heavy_col (s : B) (hs : s ∈ I.boxes box) :
      (∑ w ∈ I.words, heavy w s) ≤ L * U.choose H0 * U := by
    simp only [heavy, ← sum_filter, sum_const, nsmul_eq_mul]
    apply Nat.mul_le_mul_right _
    exact (heavyWords_card_le (h.common_le s hs)).trans
      (Nat.mul_le_mul_left L (Nat.choose_le_choose H0 (h.local_le s hs)))
  have split_row (w : W) : (I.trace w).card = ∑ s ∈ I.boxes box, (I.cell box w s).card :=
    card_eq_sum_card_fiberwise (fun z hz => mem_image_of_mem box (I.trace_subset w hz))
  apply (events_le_mul_sum_trace h.mult_le).trans (Nat.mul_le_mul_left M ?_)
  calc
    _ = ∑ w ∈ I.words, ∑ s ∈ I.boxes box, (I.cell box w s).card :=
      sum_congr rfl fun w _ => split_row w
    _ ≤ ∑ w ∈ I.words, ∑ s ∈ I.boxes box, (light w s + heavy w s) :=
      sum_le_sum fun w _ => sum_le_sum fun s hs => pay w s hs
    _ = (∑ w ∈ I.words, ∑ s ∈ I.boxes box, light w s) +
        (∑ s ∈ I.boxes box, ∑ w ∈ I.words, heavy w s) := by
      simp_rw [sum_add_distrib]; rw [sum_comm (f := heavy)]
    _ ≤ I.words.card * (V * H0) + (I.boxes box).card * (L * U.choose H0 * U) :=
      Nat.add_le_add (I.words.sum_le_card_nsmul _ _ light_row)
        ((I.boxes box).sum_le_card_nsmul _ _ heavy_col)
    _ = _ := by ac_rfl

/-- Powerset version of the bound, uniform even when `H0` varies. -/
theorem card_le (h : I.Bounds box M H0 L U V) :
    I.events.card ≤ M * (V * I.words.card * H0 + L * 2 ^ U * U * (I.boxes box).card) := by
  apply (card_le_choose h).trans
  gcongr
  exact Nat.choose_le_two_pow ..

/-- Rank-bin budgets with width `k`. No injectivity of `(word, query)` is used. -/
theorem card_le_grid {k C n : ℕ} (h : I.Bounds box M H0 L (k ^ 2) (C * (n / k + 1)))
    (hb : (I.boxes box).card ≤ (n / k + 1) ^ 2) :
    I.events.card ≤ M * (C * (n / k + 1) * I.words.card * H0 +
      L * 2 ^ (k ^ 2) * k ^ 2 * (n / k + 1) ^ 2) := by
  apply (card_le h).trans
  gcongr

end Hits

/-- Raw-finset interface. `ws` and `bs` can be larger than the actual images;
the only common-word test is the existence of an actual event for *each* queried
point. Uses the caller's decidability instances for all filters and images. -/
theorem card_le_grid_of_labels {E W Z B : Type*} [DecidableEq W] [DecidableEq Z] [DecidableEq B]
    (events : Finset E) (word : E → W) (query : E → Z) (box : Z → B) (ws : Finset W) (bs : Finset B)
    {M H0 L k C n : ℕ}
    (hw : events.image word ⊆ ws) (hs : events.image (fun e => box (query e)) ⊆ bs)
    (hb : bs.card ≤ (n / k + 1) ^ 2)
    (hm : ∀ w z, (events.filter fun e => word e = w ∧ query e = z).card ≤ M)
    (hl : ∀ s ∈ bs, ((events.image query).filter fun z => box z = s).card ≤ k ^ 2)
    (hv : ∀ w ∈ ws, ((events.filter fun e => word e = w).image (fun e => box (query e))).card ≤
      C * (n / k + 1))
    (hc : ∀ s ∈ bs, ∀ T ⊆ (events.image query).filter (fun z => box z = s), T.card = H0 →
      (ws.filter fun w => ∀ z ∈ T, ∃ e ∈ events, word e = w ∧ query e = z).card ≤ L) :
    events.card ≤ M * (C * (n / k + 1) * ws.card * H0 +
      L * 2 ^ (k ^ 2) * k ^ 2 * (n / k + 1) ^ 2) := by
  let I : Hits E W Z := ⟨events, word, query⟩
  have hW : I.words ⊆ ws := calc
    I.words = events.image word := by ext; simp only [Hits.words, I, mem_image]
    _ ⊆ ws := hw
  have hB : I.boxes box ⊆ bs := calc
    I.boxes box = events.image (fun e => box (query e)) := by
      rw [I.boxes_eq_image]; congr; exact Subsingleton.elim ..
    _ ⊆ bs := hs
  have eloc (s : B) : I.localQueries box s = (events.image query).filter (fun z => box z = s) := by
    ext; simp only [I, Hits.localQueries, mem_filter, mem_image]
  have h : I.Bounds box M H0 L (k ^ 2) (C * (n / k + 1)) := by
    constructor
    · intro w z
      calc
        _ = (events.filter fun e => word e = w ∧ query e = z).card := by congr
        _ ≤ M := hm w z
    · intro s hbs; rw [eloc]; exact hl s (hB hbs)
    · intro w hws
      rw [I.image_box_trace]
      calc
        _ = ((events.filter fun e => word e = w).image (fun e => box (query e))).card := by
          congr; exact Subsingleton.elim ..
        _ ≤ _ := hv w (hW hws)
    · intro s hbs T hT hn
      rw [eloc] at hT
      apply (card_le_card ?_).trans (hc s (hB hbs) T hT hn)
      intro w hws
      obtain ⟨hws, hall⟩ := I.mem_commonWords.mp hws
      exact mem_filter.mpr ⟨hW hws, fun z hz => I.mem_trace.mp (hall hz)⟩
  have hwords := card_le_card hW
  exact (Hits.card_le_grid h ((card_le_card hB).trans hb)).trans (by gcongr)

/-- Choose the width before the heavy fiber constant `L`, and both before `n`.
The leading light coefficient scales as `1/k`; for fixed `k,L` the heavy term
is only quadratic in `n`. All divisions in the statement are natural division. -/
theorem exists_width_budget (M H0 C K : ℕ) (hK : 0 < K) :
    ∃ k > 0, ∀ L : ℕ, ∀ᶠ n : ℕ in atTop,
      M * (C * (n / k + 1) * n ^ 2 * H0 + L * 2 ^ (k ^ 2) * k ^ 2 * (n / k + 1) ^ 2) ≤
        n ^ 3 / K := by
  let d := K * M * C * H0
  let k := 2 * d + 1
  refine ⟨k, by dsimp [k]; omega, fun L => ?_⟩
  let a := K * M * L * 2 ^ (k ^ 2) * k ^ 2
  apply (eventually_ge_atTop (2 * (d + 4 * a) + 1)).mono
  intro n hn
  have hq : 2 * (d * (n / k)) ≤ n := calc
    _ = 2 * d * (n / k) := (Nat.mul_assoc ..).symm
    _ ≤ k * (n / k) := Nat.mul_le_mul_right _ (by dsimp [k]; omega)
    _ ≤ n := Nat.mul_div_le n k
  have hscale : d * (n / k) + (d + 4 * a) ≤ n := by omega
  have hbox : n / k + 1 ≤ 2 * n := by have := Nat.div_le_self n k; omega
  apply (Nat.le_div_iff_mul_le hK).2
  calc
    _ ≤ M * (C * (n / k + 1) * n ^ 2 * H0 + L * 2 ^ (k ^ 2) * k ^ 2 * (2 * n) ^ 2) * K :=
      Nat.mul_le_mul_right K (Nat.mul_le_mul_left M (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbox 2)) _))
    _ = (d * (n / k) + (d + 4 * a)) * n ^ 2 := by dsimp only [d, a]; ring
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hscale
    _ = n ^ 3 := by ring

namespace Hits

/-- One width works eventually for all admissible sets of hit labels. Bounds
are needed only for this width. The finite sets and projections may vary with `n`. -/
theorem exists_width_eventually (M H0 L C K : ℕ) (hK : 0 < K) :
    ∃ k > 0, ∀ᶠ n : ℕ in atTop, ∀ {E W Z B : Type*} (I : Hits E W Z) (box : Z → B),
      I.words.card ≤ n ^ 2 → (I.boxes box).card ≤ (n / k + 1) ^ 2 →
      I.Bounds box M H0 L (k ^ 2) (C * (n / k + 1)) → I.events.card ≤ n ^ 3 / K := by
  obtain ⟨k, hk, hn⟩ := exists_width_budget M H0 C K hK
  refine ⟨k, hk, (hn L).mono ?_⟩
  intro n hn E W Z B I box hW hb h
  exact (card_le_grid h hb).trans ((show _ ≤ _ by gcongr).trans hn)

/-- Little-o form when binning is available at every positive width. -/
theorem card_littleO (M H0 L C K : ℕ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ {E W Z B : Type*} (I : Hits E W Z) (bin : ℕ → Z → B),
      I.words.card ≤ n ^ 2 → (∀ k > 0, (I.boxes (bin k)).card ≤ (n / k + 1) ^ 2 ∧
        I.Bounds (bin k) M H0 L (k ^ 2) (C * (n / k + 1))) → I.events.card ≤ n ^ 3 / K := by
  obtain ⟨k, hk, hn⟩ := exists_width_eventually M H0 L C K hK
  apply hn.mono
  intro n hn E W Z B I bin hW hb
  exact hn I (bin k) hW (hb k hk).1 (hb k hk).2

end Hits
end Erdos104.HeavyVisit20
