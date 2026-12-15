import Submission.Stopping
import Submission.Mask
import Submission.Approx

/-!
## Linear cycle-and-edge decomposition

The main result here is `EG.linear`. Throughout the proof, `cost` is the
least number of pieces in an edge partition, allowing just simple cycles
and single edges. The constants below are absolute and not optimized.

### From the general problem to a high-degree vertex cover

For nonempty graphs `Rotation` gives a nonempty set `S` whose closed
neighbourhood `W` has size at most `3|S|`, and a single cycle containing `S`,
unless some vertex has degree at most one. In that case delete the vertex.
Write `n = |W|`. If at least `n/6` vertices of `S` have degree at least
`n^(399/400)`, let `X` be the set of these vertices. All edges touching `X`
are in `W` and form a graph with a high-degree vertex cover `X`. A cost of
`O(n)` for these edges can be charged to the `|X|` vertices we can now delete.
Otherwise at least `n/6` vertices of `S` have lower degree. Remove the cycle:
charging `6/d^(400/399)` to each of those vertices of current degree `d` pays
for it. The charges at each vertex are summable, since its degree falls at
every charge. This argument is `EG.local_to_global` in `Potential`, with a
variable exponent. In `Sparse` the same reduction and a count of stars give a
linear bound for graphs omitting any fixed complete bipartite graph. That
result does not rely on the high-degree case below.

### The high-degree case

At sufficiently large orders we can choose an integer `q` with
`q^399 ≤ n ≤ q^400`. It suffices that every vertex of the cover `X` has
degree at least `q^398`.

* `Mask`: reserve edges `R₀` at sampling rate `1/q`, retaining at least
  `q^396` edges at every vertex of `X` and avoiding `K_{1000,1000}`. Thus
  **any** subset left over from the reserve costs only `O(n)`.
* `Approx`: outside the reserve, leave at most `nq` edges `E` at cost `O(n)`.
  This uses only a bounded number of power-saving rounds from the method of
  Conlon, Fox and Sudakov. One must not continue those rounds down to bounded
  degree, since the number of rounds would then depend on the graph.
* `Links`: with `R` the current unused reserve, remove cycles which contain
  at least `q` edges of `E` and at most twice as many edges of `R`. There
  are at most `n` removals. All but at most `q^40` vertices of `X` retain
  reserve degree at least `q^395`; call these vertices active. If there are
  `q^40` vertex-disjoint paths of length one or two in `E` with active ends,
  each such path can be extended at each end by one reserve edge to join
  at least `q^788` different pairs of vertices outside the paths. The graph
  of pairs admitting at least `q^21` such paths has enough edges to contain
  a cycle of length between `q` and `q^21` (`AuxCycle`). Use distinct paths
  for its edges to obtain a cycle of the required kind.
* `Stopping`: consequently, at the end all those short paths meet a set of
  at most `3q^40` vertices. Add the exceptional vertices. Outside this set
  there are at most `n` edges, since every remaining edge touches an active
  vertex, none joins two active vertices, and no vertex has two active
  neighbours. This leaves the case of a cover of size at most `q^42`.

### The small-cover case (`Tiny`)

Arrange each outside vertex's neighbours in an even cycle on the cover,
skipping at most three neighbours (there is no cycle if fewer than four
neighbours are available). These cycles are not required to be in the graph.
Write each as alternating matchings `A` and `B`. The
outside vertex can supply either matching by joining its pairs through itself.
Have some vertices supply `A` and request the full cycle; have the others
supply `B` without making requests. The discrepancy of supply and demand at
a pair is just a signed sum of its incidences with the `B` matchings. Choose
the signs to control the sum of squared discrepancies (`BalanceSigns`).
Discard a few requests to make slack and greedily assign labels (`Allocate`,
`Wiring`), never using the same outside vertex twice in one cycle or twice
for one pair. This yields edge-disjoint simple cycles. Because the cover is
so small, the discrepancy, discarded requests, edges inside the cover and
skipped neighbours cost only `O(n)` single edges.
-/
namespace EG
open Finset
universe u
variable {V : Type u} [DecidableEq V] {U X : Finset V} {R₀ R E : ES V} {q K : ℕ}

namespace Reserve

set_option exponentiation.threshold 1024

/-- A vertex which is no longer usable has lost at least `q^395` incident
reserve edges. -/
lemma exceptions (hq : 4 ≤ q) (hi : U.card ≤ q^400)
    (hd : ∀ x ∈ X, q^396 ≤ deg R₀ x) (sub : R ⊆ R₀)
    (budget : R₀.card ≤ R.card + 2*(U.card*q)) :
    ∃ W : Finset V, W.card ≤ q^40 ∧ ∀ x ∈ X \ W, q^395 ≤ deg R x := by
  let W := X.filter fun x => deg R x < q^395
  refine ⟨W,?_,?_⟩
  · have pos : 0 < q := by omega
    have big : 2*q^395 ≤ q^396 := pow_pad pos (by omega) (by decide)
    have d (x : V) (hx : x ∈ W) : q^395 ≤ deg (R₀ \ R) x := by
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      have := hd x hx
      have := deg_sdiff sub x
      omega
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := 395) pos)
    calc
      _ = ∑ _ ∈ W, q^395 := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ x ∈ W, deg (R₀ \ R) x := sum_le_sum d
      _ ≤ 2*(R₀ \ R).card := sum_deg_le ..
      _ ≤ 4*(U.card*q) := by have := card_sdiff_add_card_eq_card sub; omega
      _ ≤ 4*(q^400*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
      _ ≤ _ := by
        rw [← Nat.pow_succ, ← Nat.pow_add]
        exact pow_pad pos hq (by decide)
  · intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun h' => h (mem_filter.mpr ⟨hx,h'⟩)

/-- Continue consuming efficient cycles. The budget invariant charges two
units for each edge of `E` that has not yet been removed. -/
lemma consume (hq : 4 ≤ q) (lo : q^399 ≤ U.card) (hi : U.card ≤ q^400)
    (hd : ∀ x ∈ X, q^396 ≤ deg R₀ x) (r : On R₀ U)
    (sparse : ∀ F ⊆ R₀, cost F ≤ K*U.card)
    (g : On E U) (cv : Covers X E) (sub : R ⊆ R₀) (sep : Disjoint E R)
    (budget : R₀.card + 2*E.card ≤ R.card + 2*(U.card*q))
    (k : ℕ) (b : E.card ≤ k*q) :
    cost (E ∪ R) ≤ k + 11*U.card + K*U.card := by
  induction k using Nat.strong_induction_on generalizing E R with
  | h k ih =>
    by_cases h : Efficient E R q
    · obtain ⟨A,D,c,d,l,cap⟩ := h
      have ee := card_sdiff_add_card_inter E D
      have rr := card_sdiff_add_card_inter R D
      rw [inter_comm] at ee rr
      have pos : 0 < k := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,Nat.zero_mul] at b; omega
      have b' : (E \ D).card ≤ (k-1) * q := by
        rw [Nat.sub_mul, Nat.one_mul]; omega
      have w' : R₀.card + 2*(E \ D).card ≤ (R \ D).card + 2*(U.card*q) := by omega
      have spent := ih (k-1) (by omega) (g.sub sdiff_subset) (cv.sub sdiff_subset)
        (sdiff_subset.trans sub) (sep.mono sdiff_subset sdiff_subset) w' b'
      have hpay := c.pay d
      rw [show (E ∪ R) \ D = (E \ D) ∪ (R \ D) by
        ext z; simp only [mem_sdiff,mem_union]; tauto] at hpay
      omega
    · obtain ⟨W,hw,act⟩ := exceptions hq hi hd sub (by omega)
      have stop := stopping hq lo hi g (r.sub sub) sep cv act hw h
      have := sparse R sub
      exact (cost_union sep).trans (by omega)
end Reserve
set_option exponentiation.threshold 1024

/-- The local high-degree assertion at scale `q`. -/
theorem high_cover : ∃ Q K : ℕ, ∀ {V : Type u} [DecidableEq V] {G : ES V}
    {U X : Finset V} {q : ℕ}, Q ≤ q → q^399 ≤ U.card → U.card ≤ q^400 →
    On G U → X ⊆ U → Covers X G → (∀ x ∈ X, q^398 ≤ deg G x) → cost G ≤ K*U.card := by
  obtain ⟨A,hA⟩ := free_bound.{u} 1000 (by decide)
  obtain ⟨T,B,hB⟩ := approx_bound.{u} 400
  obtain ⟨Q,hQ⟩ := poly_small 800
  refine ⟨Q+T+4,B+12+A,?_⟩
  intro V inst G U X q hq lo hi g hx cv hd
  have q4 : 4 ≤ q := by omega
  obtain ⟨R,rs,fr,dr⟩ := mask (r := 1000) (by decide) q4 (hQ q (by omega)) hi g hx hd
  have r := g.sub rs
  have sp : ∀ F ⊆ R, cost F ≤ A * U.card := fun F s => hA (fr.sub s) (r.sub s)
  obtain ⟨E,es,size,bill⟩ := hB (by omega : T ≤ q) hi (g.sub (show G \ R ⊆ G from sdiff_subset))
  have e := es.trans sdiff_subset
  have d : Disjoint E R := disjoint_sdiff_self_left.mono_left es
  have fin := Reserve.consume q4 lo hi dr r sp (g.sub e) (cv.sub e) (Subset.rfl : R ⊆ R) d
    (by omega) U.card size
  have pay := cost_split (union_subset e rs)
  have eq : G \ (E ∪ R) = (G \ R) \ E := by
    ext z; simp only [mem_sdiff,mem_union]; tauto
  rw [eq] at pay
  rw [Nat.add_mul,Nat.add_mul]
  omega

private lemma degree_scale {a b c d q n : ℕ} (hq : 0 < q) (hc : 0 < c)
    (h : a * c ≤ b * b) (lo : q ^ b ≤ n) (hd : n ^ b ≤ d ^ c) : q ^ a ≤ d := by
  apply (Nat.pow_le_pow_iff_left hc.ne').mp
  refine le_trans ?_ ((Nat.pow_le_pow_left lo b).trans hd)
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right hq h

/-- The Erdős--Gallai bound, in terms of finite sets of edges. -/
theorem linear : ∃ D : ℕ, ∀ {V : Type u} [DecidableEq V] {G : ES V} {U : Finset V},
    On G U → cost G ≤ D * U.card := by
  obtain ⟨Q,K,hK⟩ := high_cover.{u}
  obtain ⟨M,hM⟩ := pow_scale 399 (Q+1)
  obtain ⟨D,hD⟩ := local_to_global.{u} 399 (M+K) (by decide)
  refine ⟨D,?_⟩
  intro V inst G U g
  apply hD _ g
  intro F _ W X f x _ cv hd
  rw [Nat.add_mul]
  by_cases sm : W.card < M
  · exact (cost_le_card F).trans (f.card.trans ((Nat.mul_le_mul_right _ sm.le).trans
      (Nat.le_add_right ..)))
  obtain ⟨q,hq,lo,hi⟩ := hM W.card (le_of_not_gt sm)
  have degrees (z : V) (hz : z ∈ X) : q^398 ≤ deg F z := by
    exact degree_scale (by omega) (by decide) (by decide) lo (hd z hz)
  exact (hK (by omega) lo hi f x cv degrees).trans (Nat.le_add_left ..)
end EG
