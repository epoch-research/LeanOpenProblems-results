import FormalConjecturesUtil

/-! # Directional subdivision seed in a dense family of bounded-degree neighbor pools. -/

namespace Erdos713.Codegree
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Turán's bound written in terms of the number of ordered nonadjacent pairs
(the latter count includes the diagonal). -/
theorem sq_card_le_nonadj (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hc : H.CliqueFree k) :
    Fintype.card V ^ 2 ≤ (k - 1) * #(univ.filter (fun p : V × V ↦ ¬ H.Adj p.1 p.2)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let n := Fintype.card V
  have he : #H.edgeFinset ≤ #(turanGraph n (r + 1)).edgeFinset := by
    simpa only [card_edgeFinset_turanGraph] using hc.card_edgeFinset_le (r := r + 1)
  have ht := (Nat.mul_le_mul_left (2 * (r + 1)) he).trans mul_card_edgeFinset_turanGraph_le
  have hd : 2 * #H.edgeFinset = #(univ.filter (fun p : V × V ↦ H.Adj p.1 p.2)) :=
    H.two_mul_card_edgeFinset
  have count : 2 * #H.edgeFinset + #(univ.filter (fun p : V × V ↦ ¬ H.Adj p.1 p.2)) = n ^ 2 := by
    rw [hd, card_filter_add_card_filter_not]
    simp [n, sq]
  change n ^ 2 ≤ _
  simp only [Nat.add_sub_cancel] at ht
  rw [show r + 2 - 1 = r + 1 by omega]
  nlinarith only [ht, congrArg ((r + 1) * ·) count]


end Erdos713.Codegree

/-
# Ordered cliques from a local quartic density bound

The density hypothesis is needed only on subsets of `X` above a fixed cutoff. The
cutoff and the clique density are chosen before the ambient finite type or graph.
-/

namespace Erdos713.Codegree

open Finset
open scoped Classical

universe u

variable {V : Type*} [Fintype V]

/-- The neighbors of `x` belonging to `U`. -/
noncomputable def neighborsIn (D : SimpleGraph V) (U : Finset V) (x : V) : Finset V :=
  D.neighborFinset x ∩ U

@[simp] theorem mem_neighborsIn (D : SimpleGraph V) (U : Finset V) (x y : V) :
    y ∈ neighborsIn D U x ↔ D.Adj x y ∧ y ∈ U := by simp [neighborsIn]

/-- The ordered adjacency-pair count in `U` (an internal edge contributes twice). -/
noncomputable def orderedAdjCount (D : SimpleGraph V) (U : Finset V) : ℕ :=
  ∑ x ∈ U, (neighborsIn D U x).card

/-- Expand the count using any supplied neighborhood `Fintype`s. -/
theorem orderedAdjCount_eq_sum (D : SimpleGraph V) [D.LocallyFinite] [DecidableEq V]
    (U : Finset V) : orderedAdjCount D U = ∑ x ∈ U, (D.neighborFinset x ∩ U).card := by
  apply sum_congr rfl
  intro x _
  exact congrArg Finset.card (by ext y; simp only [mem_neighborsIn, mem_inter,
    SimpleGraph.mem_neighborFinset])

/-- Quartic lower density only for subsets `U ⊆ X` of size at least `ρ * |V|`. -/
def LocalQuarticDensity (D : SimpleGraph V) (X : Finset V) (a ρ : ℝ) : Prop :=
  ∀ U ⊆ X, ρ * (Fintype.card V : ℝ) ≤ U.card →
    a * ((U.card : ℝ) / Fintype.card V) ^ 4 * (Fintype.card V : ℝ) ^ 2 ≤ orderedAdjCount D U

/-- Ordered `k`-cliques contained in `U`, as a filter of functions (not embeddings).
Pairwise adjacency in a loopless graph already forces the entries to be distinct. -/
noncomputable def orderedCliques (D : SimpleGraph V) (k : ℕ) (U : Finset V) : Finset (Fin k → V) :=
  univ.filter fun f ↦ (∀ i, f i ∈ U) ∧ Pairwise (fun i j ↦ D.Adj (f i) (f j))

@[simp] theorem mem_orderedCliques (D : SimpleGraph V) (k : ℕ) (U : Finset V) (f : Fin k → V) :
    f ∈ orderedCliques D k U ↔ (∀ i, f i ∈ U) ∧ Pairwise (fun i j ↦ D.Adj (f i) (f j)) :=
  mem_filter_univ _

@[simp] theorem card_orderedCliques_zero (D : SimpleGraph V) (U : Finset V) :
    (orderedCliques D 0 U).card = 1 := by
  have h : orderedCliques D 0 U = univ := by
    ext f
    simp only [mem_orderedCliques, mem_univ, iff_true]
    exact ⟨fun i ↦ i.elim0, Subsingleton.pairwise⟩
  simp [h]

/-- Prepending `x` is allowed exactly for cliques in its neighborhood inside `U`. -/
theorem mem_orderedCliques_cons (D : SimpleGraph V) (k : ℕ) (U : Finset V) (x : V) (f : Fin k → V) :
    Fin.cons x f ∈ orderedCliques D (k + 1) U ↔ x ∈ U ∧ f ∈ orderedCliques D k (neighborsIn D U x) := by
  simp only [mem_orderedCliques, Fin.forall_fin_succ, pairwise_fin_succ_iff,
    Fin.cons_zero, Fin.cons_succ, mem_neighborsIn]
  constructor
  · rintro ⟨⟨hx, hf⟩, _, hxf, hp⟩
    exact ⟨hx, fun i ↦ ⟨hxf i, hf i⟩, hp⟩
  · rintro ⟨hx, hf, hp⟩
    exact ⟨⟨hx, fun i ↦ (hf i).2⟩, fun i ↦ (hf i).1.symm, fun i ↦ (hf i).1, hp⟩

/-- Exact recurrence, counting by the first vertex of the ordered clique. -/
theorem card_orderedCliques_succ (D : SimpleGraph V) (k : ℕ) (U : Finset V) :
    (orderedCliques D (k + 1) U).card = ∑ x ∈ U, (orderedCliques D k (neighborsIn D U x)).card := by
  rw [← card_sigma]
  exact card_bij' (fun f _ ↦ ⟨f 0, Fin.tail f⟩) (fun p _ ↦ Fin.cons p.1 p.2)
    (fun f hf ↦ by rw [mem_sigma, ← mem_orderedCliques_cons, Fin.cons_self_tail]; exact hf)
    (fun p hp ↦ (mem_orderedCliques_cons ..).2 (mem_sigma.1 hp))
    (fun f _ ↦ Fin.cons_self_tail f) (fun p _ ↦ by simp)

/-- If the degree sum is at least `c * n^2`, at least `(c/2) * n` vertices have
inner degree at least `(c/2) * n`, where `n` is the ambient number of vertices. -/
theorem many_large_inner_degrees (D : SimpleGraph V) (U : Finset V) {c : ℝ}
    (hn : 0 < Fintype.card V) (hc : 0 ≤ c)
    (h : c * (Fintype.card V : ℝ) ^ 2 ≤ orderedAdjCount D U) :
    c / 2 * Fintype.card V ≤ ((U.filter fun x ↦
      c / 2 * Fintype.card V ≤ ((neighborsIn D U x).card : ℝ)).card : ℝ) := by
  let n : ℝ := Fintype.card V
  let d (x : V) : ℝ := (neighborsIn D U x).card
  let P (x : V) := c / 2 * n ≤ d x
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hU : (U.card : ℝ) ≤ n := Nat.cast_le.mpr U.card_le_univ
  have hd (x : V) : d x ≤ n := Nat.cast_le.mpr (neighborsIn D U x).card_le_univ
  have ht : 0 ≤ c / 2 * n := by positivity
  have hbound (x : V) : d x ≤ (if P x then n else 0) + c / 2 * n := by
    split_ifs with hp
    · exact (hd x).trans (le_add_of_nonneg_right ht)
    · simpa only [zero_add] using (lt_of_not_ge hp).le
  have hs : c * n ^ 2 ≤ ∑ x ∈ U, d x := by
    simpa only [n, d, orderedAdjCount, Nat.cast_sum] using h
  have hsplit := hs.trans (sum_le_sum fun x _ ↦ hbound x)
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at hsplit
  change c / 2 * n ≤ ((U.filter P).card : ℝ)
  apply (mul_le_mul_iff_left₀ hn').mp
  nlinarith only [hsplit, mul_le_mul_of_nonneg_right hU ht]

/-- Density guaranteed for a next neighborhood, and for the set of possible heads. -/
noncomputable def cliqueStep (η a : ℝ) : ℝ := a * η ^ 4 / 2

theorem cliqueStep_pos {η a : ℝ} (hη : 0 < η) (ha : 0 < a) : 0 < cliqueStep η a := by
  unfold cliqueStep
  positivity

/-- Minimum of `1` and the densities at which the greedy proof uses the local hypothesis. -/
noncomputable def cliqueCutoff : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, η, a => min η (cliqueCutoff k (cliqueStep η a) a)

/-- Product of the densities of possible heads along the greedy recursion. -/
noncomputable def cliqueCoeff : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, η, a => cliqueStep η a * cliqueCoeff k (cliqueStep η a) a

theorem cliqueCutoff_pos (k : ℕ) {η a : ℝ} (hη : 0 < η) (ha : 0 < a) :
    0 < cliqueCutoff k η a := by
  induction k generalizing η with
  | zero => exact zero_lt_one
  | succ k ih => exact lt_min hη (ih (cliqueStep_pos hη ha))

theorem cliqueCoeff_pos (k : ℕ) {η a : ℝ} (hη : 0 < η) (ha : 0 < a) :
    0 < cliqueCoeff k η a := by
  induction k generalizing η with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos (cliqueStep_pos hη ha) (ih (cliqueStep_pos hη ha))

/-- Use the local bound at `U`. It suffices that the requested density `η` clears
`ρ`; no condition is imposed on smaller subsets. -/
theorem LocalQuarticDensity.many_neighbors {D : SimpleGraph V} {X U : Finset V} {a ρ η : ℝ}
    (hD : LocalQuarticDensity D X a ρ) (hn : 0 < Fintype.card V) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (hρη : ρ ≤ η) (hUX : U ⊆ X) (hU : η * (Fintype.card V : ℝ) ≤ U.card) :
    cliqueStep η a * Fintype.card V ≤ ((U.filter fun x ↦
      cliqueStep η a * Fintype.card V ≤ ((neighborsIn D U x).card : ℝ)).card : ℝ) := by
  have hn' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
  have hratio : η ≤ (U.card : ℝ) / Fintype.card V := (le_div_iff₀ hn').2 hU
  have hloc := hD U hUX ((mul_le_mul_of_nonneg_right hρη hn'.le).trans hU)
  apply many_large_inner_degrees D U (c := a * η ^ 4) hn (mul_nonneg ha (pow_nonneg hη _))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη hratio 4) ha)
    (sq_nonneg _)).trans hloc

/-- Quantitative form for **any** `U ⊆ X`. The local axiom is fixed once for `X`,
and need only start at a cutoff `ρ ≤ cliqueCutoff k η a`. -/
theorem dense_clique_count_of_cutoff {D : SimpleGraph V} {X : Finset V} {a ρ : ℝ}
    (hD : LocalQuarticDensity D X a ρ) (hn : 0 < Fintype.card V) (ha : 0 < a)
    (k : ℕ) {η : ℝ} (hη : 0 < η) (hρ : ρ ≤ cliqueCutoff k η a)
    {U : Finset V} (hUX : U ⊆ X) (hU : η * (Fintype.card V : ℝ) ≤ U.card) :
    cliqueCoeff k η a * (Fintype.card V : ℝ) ^ k ≤ (orderedCliques D k U).card := by
  induction k generalizing η U with
  | zero => simp [cliqueCoeff]
  | succ k ih =>
    let n : ℝ := Fintype.card V
    let β := cliqueStep η a
    let δ := cliqueCoeff k β a
    let B := U.filter fun x ↦ β * n ≤ ((neighborsIn D U x).card : ℝ)
    have hβ : 0 < β := cliqueStep_pos hη ha
    have hδ : 0 < δ := cliqueCoeff_pos _ hβ ha
    obtain ⟨hρη, hρ'⟩ : ρ ≤ η ∧ ρ ≤ cliqueCutoff k β a := le_min_iff.1 hρ
    have hB : β * n ≤ (B.card : ℝ) := hD.many_neighbors hn ha.le hη.le hρη hUX hU
    have hext (x : V) (hx : x ∈ B) : δ * n ^ k ≤ (orderedCliques D k (neighborsIn D U x)).card :=
      ih hβ hρ' (fun _ hy ↦ hUX ((mem_neighborsIn ..).1 hy).2) (mem_filter.1 hx).2
    rw [card_orderedCliques_succ, Nat.cast_sum]
    calc
      _ = (β * n) * (δ * n ^ k) := by change (β * δ) * n ^ (k + 1) = _; ring
      _ ≤ (B.card : ℝ) * (δ * n ^ k) :=
        mul_le_mul_of_nonneg_right hB (mul_nonneg hδ.le (pow_nonneg (Nat.cast_nonneg _) _))
      _ = ∑ _x ∈ B, δ * n ^ k := by simp
      _ ≤ ∑ x ∈ B, ((orderedCliques D k (neighborsIn D U x)).card : ℝ) := sum_le_sum hext
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)

/-- Uniform dense clique counting: choose positive `ρ, δ` from `k, η, a` alone, then
apply to any nonempty finite vertex type, graph and set. No lower bound is required
for the ordered adjacency-pair count on subsets smaller than `ρ * |V|`. -/
theorem dense_clique_count (k : ℕ) (η a : ℝ) (hη : 0 < η) (ha : 0 < a) :
    ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {V : Type u} [Fintype V] (D : SimpleGraph V) (X : Finset V),
      0 < Fintype.card V → η * (Fintype.card V : ℝ) ≤ X.card → LocalQuarticDensity D X a ρ →
      δ * (Fintype.card V : ℝ) ^ k ≤ (orderedCliques D k X).card := by
  refine ⟨cliqueCutoff k η a, cliqueCutoff_pos k hη ha, cliqueCoeff k η a, cliqueCoeff_pos k hη ha, ?_⟩
  intro V inst D X hn hX hD
  exact dense_clique_count_of_cutoff hD hn ha k hη le_rfl (Subset.refl X) hX

end Erdos713.Codegree

/-
# Bad ordered tuples in a graph of bounded maximum degree

We count functions, not embeddings. With the witnessing positions and a vertex `w`
fixed, only two or three coordinates are constrained; all others are free. Summing
these product counts over witnesses is enough even if a tuple has several witnesses.
-/

namespace Erdos713.Codegree

open Finset Filter
open scoped Classical

/-- A tuple has an adjacent pair of entries, or three distinct positions whose
entries have a common neighbor. Distinct positions need not have distinct values. -/
def BadTuple {V : Type*} {k : ℕ} (G : SimpleGraph V) (f : Fin k → V) : Prop :=
  (∃ i j, i ≠ j ∧ G.Adj (f i) (f j)) ∨
    ∃ i j l, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ ∃ w, G.Adj (f i) w ∧ G.Adj (f j) w ∧ G.Adj (f l) w

/-- The bad ordered `k`-tuples, as a subset of all functions on `Fin k`. -/
noncomputable def badTuples {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Fin k → V) := univ.filter (BadTuple G)

@[simp] theorem mem_badTuples {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (f : Fin k → V) : f ∈ badTuples G k ↔ BadTuple G f := mem_filter_univ _

/-- Count by multiplying the allowed coordinate sizes on `S`, with unrestricted
choices off `S`. -/
private theorem card_le_box {k n : ℕ} {T : Finset (Fin k → Fin n)} (S : Finset (Fin k))
    (L : Fin k → Finset (Fin n)) (hT : ∀ f ∈ T, ∀ i ∈ S, f i ∈ L i) :
    T.card ≤ (∏ i ∈ S, (L i).card) * n ^ (k - S.card) := by
  let B (i : Fin k) := if i ∈ S then L i else univ
  have hsub : T ⊆ Fintype.piFinset B := by
    intro f hf
    refine Fintype.mem_piFinset.2 fun i ↦ ?_
    by_cases hi : i ∈ S
    · simpa only [B, if_pos hi] using hT f hf i hi
    · simp [B, hi]
  refine (card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset]
  simp only [B, prod_apply_ite, filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter,
    prod_const, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

private noncomputable def pairFiber {k n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin k)
    (w : Fin n) : Finset (Fin k → Fin n) :=
  univ.filter fun f ↦ i ≠ j ∧ f i = w ∧ G.Adj w (f j)

private theorem card_pairFiber {k n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite]
    (i j : Fin k) (w : Fin n) :
    (pairFiber G i j w).card ≤ G.degree w * n ^ (k - 2) := by
  by_cases hij : i = j
  · simp [pairFiber, hij]
  let L (r : Fin k) : Finset (Fin n) := if r = i then {w} else G.neighborFinset w
  have h := card_le_box (T := pairFiber G i j w) {i, j} L (by
    intro f hf r hr
    obtain ⟨_, hfi, hfj⟩ := (mem_filter.1 hf).2
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · simpa [L] using hfi
    · simpa [L, Ne.symm hij] using hfj)
  simpa [L, hij, Ne.symm hij, card_pair hij] using h

private noncomputable def tripleFiber {k n : ℕ} (G : SimpleGraph (Fin n)) (i j l : Fin k)
    (w : Fin n) : Finset (Fin k → Fin n) :=
  univ.filter fun f ↦ (i ≠ j ∧ j ≠ l ∧ i ≠ l) ∧
    G.Adj (f i) w ∧ G.Adj (f j) w ∧ G.Adj (f l) w

private theorem card_tripleFiber {k n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite]
    (i j l : Fin k) (w : Fin n) :
    (tripleFiber G i j l w).card ≤ G.degree w ^ 3 * n ^ (k - 3) := by
  by_cases hd : i ≠ j ∧ j ≠ l ∧ i ≠ l
  · have hs : ({i, j, l} : Finset (Fin k)).card = 3 :=
      card_triple_eq_three_iff.2 ⟨hd.1, hd.2.2, hd.2.1⟩
    have h := card_le_box (T := tripleFiber G i j l w) {i, j, l} (fun _ ↦ G.neighborFinset w) (by
      intro f hf r hr
      obtain ⟨_, hi, hj, hl⟩ := (mem_filter.1 hf).2
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · simpa using hi.symm
      · simpa using hj.symm
      · simpa using hl.symm)
    simpa only [prod_const, hs, SimpleGraph.card_neighborFinset_eq_degree] using h
  · simp [tripleFiber, hd]

/-- Union bound for a finite family of events, using a uniform real bound on the
cardinality of each event. -/
private theorem card_biUnion_univ_le {ι α : Type*} [Fintype ι] [DecidableEq α]
    (F : ι → Finset α) {B : ℝ} (hF : ∀ i, ((F i).card : ℝ) ≤ B) :
    ((univ.biUnion F).card : ℝ) ≤ Fintype.card ι * B := by
  calc
    _ ≤ ∑ i, ((F i).card : ℝ) := by exact_mod_cast card_biUnion_le (s := univ) (t := F)
    _ ≤ ∑ _i : ι, B := sum_le_sum fun i _ ↦ hF i
    _ = _ := by simp

/-- A quantitative union bound: sum over ordered position pairs/triples, then over
the `n` choices of the first vertex of an edge or the common neighbor of a triple. -/
theorem card_badTuples_le {k n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite] {D : ℝ}
    (hdeg : ∀ x, (G.degree x : ℝ) ≤ D) :
    ((badTuples G k).card : ℝ) ≤
      (k : ℝ) ^ 2 * n * D * (n : ℝ) ^ (k - 2) +
      (k : ℝ) ^ 3 * n * D ^ 3 * (n : ℝ) ^ (k - 3) := by
  let P (p : Fin k × Fin k × Fin n) := pairFiber G p.1 p.2.1 p.2.2
  let T (t : Fin k × Fin k × Fin k × Fin n) := tripleFiber G t.1 t.2.1 t.2.2.1 t.2.2.2
  have hcover : badTuples G k ⊆ univ.biUnion P ∪ univ.biUnion T := by
    intro f hf
    rcases (mem_badTuples G k f).1 hf with ⟨i, j, hij, ha⟩ | ⟨i, j, l, hij, hjl, hil, w, hw⟩
    · exact mem_union_left _ (mem_biUnion.2 ⟨(i, j, f i), mem_univ _,
        mem_filter.2 ⟨mem_univ _, hij, rfl, ha⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨(i, j, l, w), mem_univ _,
        mem_filter.2 ⟨mem_univ _, ⟨hij, hjl, hil⟩, hw⟩⟩)
  have hP (p : Fin k × Fin k × Fin n) : ((P p).card : ℝ) ≤ D * (n : ℝ) ^ (k - 2) := calc
    _ ≤ (G.degree p.2.2 : ℝ) * (n : ℝ) ^ (k - 2) := by
      exact_mod_cast card_pairFiber G p.1 p.2.1 p.2.2
    _ ≤ _ := mul_le_mul_of_nonneg_right (hdeg _) (by positivity)
  have hT (t : Fin k × Fin k × Fin k × Fin n) : ((T t).card : ℝ) ≤ D ^ 3 * (n : ℝ) ^ (k - 3) := calc
    _ ≤ (G.degree t.2.2.2 : ℝ) ^ 3 * (n : ℝ) ^ (k - 3) := by
      exact_mod_cast card_tripleFiber G t.1 t.2.1 t.2.2.1 t.2.2.2
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg _) 3)
      (by positivity)
  calc
    _ ≤ ((univ.biUnion P).card : ℝ) + ((univ.biUnion T).card : ℝ) := by
      exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
    _ ≤ _ := (add_le_add (card_biUnion_univ_le P hP) (card_biUnion_univ_le T hT)).trans_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring)

/-- Both contributions have the same loss: after multiplication by `s = √x`,
they are constant multiples of `x ^ k`. -/
private theorem scale_tuple_bound {k : ℕ} (hk : 3 ≤ k) (K x s : ℝ) (hs : s ^ 2 = x) :
    ((k : ℝ) ^ 2 * x * (K * s) * x ^ (k - 2) +
      (k : ℝ) ^ 3 * x * (K * s) ^ 3 * x ^ (k - 3)) * s =
      ((k : ℝ) ^ 2 * K + (k : ℝ) ^ 3 * K ^ 3) * x ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show r + 3 - 2 = r + 1 by omega, Nat.add_sub_cancel, pow_add x r 1, pow_one,
    pow_add x r 3, ← hs]
  ring

/-- Uniformly in graphs of maximum degree at most `K * √n`, the number of bad
ordered `k`-tuples is eventually strictly less than `τ * n ^ k`. -/
theorem eventually_card_badTuples_lt (k : ℕ) (hk : 3 ≤ k) (K τ : ℝ) (hK : 0 < K) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [G.LocallyFinite],
      (∀ x, (G.degree x : ℝ) ≤ K * Real.sqrt n) →
      ((badTuples G k).card : ℝ) < τ * (n : ℝ) ^ k := by
  let C := (k : ℝ) ^ 2 * K + (k : ℝ) ^ 3 * K ^ 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htend : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_gt_atTop (C / τ)] with n hn
  have hs : 0 < Real.sqrt n := (div_nonneg hC hτ.le).trans_lt hn
  have hsmall : C < τ * Real.sqrt n := by simpa [mul_comm] using (div_lt_iff₀ hτ).1 hn
  intro G inst hdeg
  apply (mul_lt_mul_iff_left₀ hs).mp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_badTuples_le (k := k) G hdeg) hs.le
    _ = C * (n : ℝ) ^ k := scale_tuple_bound hk K _ _ (Real.sq_sqrt (Nat.cast_nonneg n))
    _ < (τ * Real.sqrt n) * (n : ℝ) ^ k :=
      mul_lt_mul_of_pos_right hsmall (pow_pos (Real.sqrt_pos.1 hs) _)
    _ = _ := by ring

/-- Any family of positive `k`-tuple density contains a clean tuple, for all
sufficiently large graphs satisfying the degree bound. -/
theorem clean_of_many (k : ℕ) (hk : 3 ≤ k) (K τ : ℝ) (hK : 0 < K) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [G.LocallyFinite],
      (∀ x, (G.degree x : ℝ) ≤ K * Real.sqrt n) → ∀ A : Finset (Fin k → Fin n),
      τ * (n : ℝ) ^ k ≤ (A.card : ℝ) → ∃ f ∈ A,
        (∀ i j, ¬G.Adj (f i) (f j)) ∧
        (∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ w,
          ¬(G.Adj (f i) w ∧ G.Adj (f j) w ∧ G.Adj (f l) w)) := by
  filter_upwards [eventually_card_badTuples_lt k hk K τ hK hτ] with n hn
  intro G inst hdeg A hA
  obtain ⟨f, hf, hclean⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp ((hn G hdeg).trans_le hA))
  have hgood : ¬BadTuple G f := fun h ↦ hclean ((mem_badTuples G k f).2 h)
  refine ⟨f, hf, ?_, ?_⟩
  · intro i j h
    exact hgood (Or.inl ⟨i, j, fun he ↦ h.ne (congrArg f he), h⟩)
  · intro i j l hij hjl hil w hw
    exact hgood (Or.inr ⟨i, j, l, hij, hjl, hil, w, hw⟩)

end Erdos713.Codegree

/- # Directional root-pool graph. -/
namespace Erdos713.Dir20
open SimpleGraph Finset Filter
open scoped Classical

/-- Directed intersection graph of row-neighborhood pools. -/
noncomputable def pairGraph {V W : Type*} (pool : V → Finset W) (h : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ h ≤ (pool x ∩ pool y).card
  symm := ⟨fun x y e ↦ ⟨e.1.symm, by rw [inter_comm]; exact e.2⟩⟩
  loopless := ⟨fun _ e ↦ e.1 rfl⟩

@[simp] lemma pairGraph_adj {V W : Type*} (pool : V → Finset W) (h : ℕ) (x y : V) :
    (pairGraph pool h).Adj x y ↔ x ≠ y ∧ h ≤ (pool x ∩ pool y).card := Iff.rfl

/-- An oriented-rooted subdivision in an arbitrary family of allowed port lists. -/
def HasSeed (P T : Type*) {V : Type*} (pool : V → Finset V) : Prop :=
  ∃ f : P ⊕ T ↪ V, ∃ g : P × T ↪ V, (∀ a b, f a ≠ g b) ∧
    ∀ (p : P) (t : T), g (p,t) ∈ pool (f (.inl p)) ∧ g (p,t) ∈ pool (f (.inr t))
end Erdos713.Dir20

/- # Local density of the one-intersection graph of directed row pools -/

namespace Erdos713.Dir20

open Erdos713.Codegree SimpleGraph Finset Filter
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Rows of `S` using the port `y`. -/
private noncomputable def fiber (pool : V → Finset V) (S : Finset V) (y : V) : Finset V :=
  S.filter fun x ↦ y ∈ pool x

private theorem sum_fiber (pool : V → Finset V) (S : Finset V) :
    ∑ y, (fiber pool S y).card = ∑ x ∈ S, (pool x).card := by
  let R (x y : V) := y ∈ pool x
  have hrow (x : V) : univ.bipartiteAbove R x = pool x := by
    ext y; simp only [mem_bipartiteAbove, mem_univ, true_and, R]
  calc
    _ = ∑ x ∈ S, (univ.bipartiteAbove R x).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := univ) R).symm
    _ = _ := by simp_rw [hrow]

private theorem card_adj_pairs (D : SimpleGraph V) (S : Finset V) :
    ((S ×ˢ S).filter fun p ↦ D.Adj p.1 p.2).card = orderedAdjCount D S := by
  rw [card_filter, sum_product, orderedAdjCount]
  refine sum_congr rfl fun x _ ↦ ?_
  change (∑ y ∈ S, if D.Adj x y then 1 else 0) = _
  rw [← card_filter]
  exact congrArg Finset.card (by ext y; simp only [mem_filter, mem_neighborsIn, and_comm])

/-- Apply Turán in each port fiber. A distinct nonedge seen in such a fiber is
an edge of the one-intersection graph, and can occur at fewer than `h` ports. -/
private theorem turan_fibers (pool : V → Finset V) (S : Finset V) {k h : ℕ}
    (hk : 2 ≤ k) (hc : (pairGraph pool h).CliqueFree k) :
    (∑ y, (fiber pool S y).card ^ 2) ≤ (k - 1) *
      ((∑ x ∈ S, (pool x).card) + h * orderedAdjCount (pairGraph pool 1) S) := by
  let A := (S ×ˢ S).filter fun p ↦ (pairGraph pool 1).Adj p.1 p.2
  let T := A.filter fun p ↦ (pool p.1 ∩ pool p.2).card < h
  let R (p : V × V) (y : V) := y ∈ pool p.1 ∩ pool p.2
  let L (y : V) := T.bipartiteBelow R y
  have hloc (y : V) : (fiber pool S y).card ^ 2 ≤ (k - 1) * ((fiber pool S y).card + (L y).card) := by
    let s := fiber pool S y
    let H : SimpleGraph s := (pairGraph pool h).induce (s : Set V)
    have hH : H.CliqueFree k := ((pairGraph pool h).cliqueFree_induce_iff _ _).2 hc.cliqueFreeOn
    have hi : #(univ.filter (fun p : s × s ↦ ¬ H.Adj p.1 p.2)) ≤ #(s.diag ∪ L y) := by
      refine card_le_card_of_injOn (Prod.map Subtype.val Subtype.val) ?_
        (Subtype.val_injective.prodMap Subtype.val_injective).injOn
      rintro ⟨x, z⟩ hp
      have hn : ¬ (pairGraph pool h).Adj x z := (mem_filter.1 hp).2
      by_cases he : (x : V) = z
      · exact mem_union_left _ (mem_diag.2 ⟨x.property, he⟩)
      · have hx : (x : V) ∈ S ∧ y ∈ pool x := mem_filter.1 x.property
        have hz : (z : V) ∈ S ∧ y ∈ pool z := mem_filter.1 z.property
        have hy : y ∈ pool (x : V) ∩ pool (z : V) := mem_inter.2 ⟨hx.2, hz.2⟩
        have ha : ((x : V), (z : V)) ∈ A := mem_filter.2
          ⟨mem_product.2 ⟨hx.1, hz.1⟩, he, card_pos.2 ⟨y, hy⟩⟩
        have ht : ((x : V), (z : V)) ∈ T := mem_filter.2 ⟨ha, lt_of_not_ge (fun hg ↦ hn ⟨he, hg⟩)⟩
        exact mem_union_right _ ((mem_bipartiteBelow R).2 ⟨ht, hy⟩)
    have ht := sq_card_le_nonadj H hk hH
    rw [Fintype.card_coe] at ht
    exact ht.trans (Nat.mul_le_mul_left _ (hi.trans <| by
      simpa only [diag_card] using card_union_le s.diag (L y)))
  have habove (p : V × V) : univ.bipartiteAbove R p = pool p.1 ∩ pool p.2 := by
    ext y; simp only [mem_bipartiteAbove, mem_univ, true_and, R]
  have hlight : ∑ y, (L y).card ≤ h * orderedAdjCount (pairGraph pool 1) S := calc
    _ = ∑ p ∈ T, (univ.bipartiteAbove R p).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := univ) R).symm
    _ ≤ ∑ _p ∈ T, h := sum_le_sum fun p hp ↦ by rw [habove]; exact (mem_filter.1 hp).2.le
    _ = h * T.card := by simp [Nat.mul_comm]
    _ ≤ h * A.card := Nat.mul_le_mul_left _ (card_le_card (filter_subset ..))
    _ = _ := by rw [show A.card = _ from card_adj_pairs (pairGraph pool 1) S]
  calc
    _ ≤ ∑ y, (k - 1) * ((fiber pool S y).card + (L y).card) := sum_le_sum fun y _ ↦ hloc y
    _ = (k - 1) * ((∑ x ∈ S, (pool x).card) + ∑ y, (L y).card) := by
      rw [← mul_sum, sum_add_distrib, sum_fiber]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left hlight _)

/-- On rows of size at least `t * √n`, Cauchy gives quadratic mass in the fibers. -/
private theorem fiber_mass_lower {n : ℕ} (pool : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    {t : ℝ} (hn : 0 < (n : ℝ)) (ht : 0 ≤ t) (hd : ∀ x ∈ S, t * Real.sqrt n ≤ ((pool x).card : ℝ)) :
    t ^ 2 * (S.card : ℝ) ^ 2 ≤ ∑ y, ((fiber pool S y).card : ℝ) ^ 2 := by
  let d (y : Fin n) : ℝ := (fiber pool S y).card
  have hinc : ∑ y, d y = ∑ x ∈ S, ((pool x).card : ℝ) := by
    dsimp only [d]; exact_mod_cast sum_fiber pool S
  have hsum : t * Real.sqrt n * (S.card : ℝ) ≤ ∑ y, d y := calc
    _ = ∑ _x ∈ S, t * Real.sqrt n := by simp [mul_comm]
    _ ≤ ∑ x ∈ S, ((pool x).card : ℝ) := sum_le_sum hd
    _ = _ := hinc.symm
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    _ = (t * Real.sqrt n * (S.card : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn.le]; ring
    _ ≤ (∑ y, d y) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
    _ ≤ _ := by simpa [d] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n ↦ (1 : ℝ)) d

private theorem large_rows {n : ℕ} (pool : Fin n → Finset (Fin n)) {K t : ℝ}
    (hn : 0 < (n : ℝ)) (hK : 0 < K) (ht : 0 ≤ t)
    (hmax : ∀ x, ((pool x).card : ℝ) ≤ K * Real.sqrt n)
    (havg : (t + t) * n * Real.sqrt n ≤ ∑ x, ((pool x).card : ℝ)) :
    ∃ X : Finset (Fin n), t / K * n ≤ (X.card : ℝ) ∧
      ∀ x ∈ X, t * Real.sqrt n ≤ ((pool x).card : ℝ) := by
  let r := Real.sqrt n
  have hr : 0 < r := Real.sqrt_pos.2 hn
  let P (x : Fin n) := t * r ≤ ((pool x).card : ℝ)
  let X := univ.filter P
  refine ⟨X, ?_, fun _ hx ↦ (mem_filter.1 hx).2⟩
  have hx (x : Fin n) : ((pool x).card : ℝ) ≤ (if P x then K * r else 0) + t * r := by
    by_cases h : P x
    · rw [if_pos h]; exact (hmax x).trans (le_add_of_nonneg_right (mul_nonneg ht hr.le))
    · rw [if_neg h, zero_add]; exact (lt_of_not_ge h).le
  have hsplit := havg.trans (sum_le_sum (s := univ) (fun x _ ↦ hx x))
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin] at hsplit
  apply (mul_le_mul_iff_left₀ (mul_pos hK hr)).mp
  calc
    _ = t * n * r := by field_simp
    _ ≤ _ := by
      change t * n * r ≤ ((univ.filter P).card : ℝ) * (K * r)
      change (t + t) * n * r ≤ _ at hsplit
      linarith only [hsplit]

/-- The normalized quartic bound is weaker than the quadratic one for `s ≤ n`. -/
private theorem quartic_le_quadratic {a s n : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hn : 0 < n)
    (hsn : s ≤ n) : a * (s / n) ^ 4 * n ^ 2 ≤ a * s ^ 2 := by
  have hratio : s / n ≤ 1 := (div_le_one hn).2 hsn
  calc
    _ = (a * ((s / n) * n) ^ 2) * (s / n) ^ 2 := by ring
    _ = (a * s ^ 2) * (s / n) ^ 2 := by rw [div_mul_cancel₀ _ hn.ne']
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ha (sq_nonneg _))
      (pow_le_one₀ (div_nonneg hs hn.le) hratio)

/-- High row mass and the absence of a `k`-clique of `h`-intersecting pools
force uniform local quartic density in the one-intersection graph. -/
theorem directional_mass (k h : ℕ) (hk : 2 ≤ k) (hh : 1 ≤ h) (K ε : ℝ)
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ a > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ pool : Fin n → Finset (Fin n),
        (∀ x, ((pool x).card : ℝ) ≤ K * Real.sqrt n) →
        ε * n * Real.sqrt n ≤ ∑ x, ((pool x).card : ℝ) →
        (pairGraph pool h).CliqueFree k →
        ∃ X : Finset (Fin n), η * n ≤ (X.card : ℝ) ∧ LocalQuarticDensity (pairGraph pool 1) X a ρ := by
  let t := ε / 2
  let r : ℝ := (k - 1 : ℕ)
  let β := t ^ 2 / (2 * r)
  have ht : 0 < t := by dsimp [t]; positivity
  have hr : 0 < r := Nat.cast_pos.2 (by omega)
  have hh' : 0 < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hβ : 0 < β := div_pos (pow_pos ht _) (by positivity)
  have hβeq : t ^ 2 = 2 * r * β := by dsimp only [β]; field_simp
  refine ⟨t / K, div_pos ht hK, β / (h : ℝ), div_pos hβ hh', ?_⟩
  intro ρ hρ
  have htend : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (K / (β * ρ)), eventually_gt_atTop (0 : ℕ)] with n hroot hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hcut : K * Real.sqrt n ≤ β * (ρ * n) := calc
    _ ≤ (Real.sqrt n * (β * ρ)) * Real.sqrt n := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (mul_pos hβ hρ)).1 hroot) (Real.sqrt_nonneg _)
    _ = β * (ρ * (Real.sqrt n) ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt hn'.le]
  intro pool hmax havg hc
  have hsum : (t + t) * n * Real.sqrt n ≤ ∑ x, ((pool x).card : ℝ) := by
    rwa [show t + t = ε by dsimp only [t]; ring]
  obtain ⟨X, hX, hdegree⟩ := large_rows pool hn' hK ht.le hmax hsum
  refine ⟨X, hX, ?_⟩
  intro S hSX hsize
  simp only [Fintype.card_fin] at hsize ⊢
  have hlow := fiber_mass_lower pool S hn' ht.le (fun x hx ↦ hdegree x (hSX hx))
  have hup : (∑ y, ((fiber pool S y).card : ℝ) ^ 2) ≤
      r * ((∑ x ∈ S, ((pool x).card : ℝ)) + (h : ℝ) * orderedAdjCount (pairGraph pool 1) S) := by
    dsimp only [r]; exact_mod_cast turan_fibers pool S hk hc
  have hd : (∑ x ∈ S, ((pool x).card : ℝ)) ≤ β * (S.card : ℝ) ^ 2 := calc
    _ ≤ ∑ _x ∈ S, K * Real.sqrt n := sum_le_sum (fun x _ ↦ hmax x)
    _ = (S.card : ℝ) * (K * Real.sqrt n) := by simp
    _ ≤ (S.card : ℝ) * (β * (S.card : ℝ)) := mul_le_mul_of_nonneg_left
      (hcut.trans (mul_le_mul_of_nonneg_left hsize hβ.le)) (Nat.cast_nonneg _)
    _ = _ := by ring
  have hmass : β * (S.card : ℝ) ^ 2 ≤ (h : ℝ) * orderedAdjCount (pairGraph pool 1) S := by
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [hβeq] at hlow
    linarith only [hlow.trans hup, mul_le_mul_of_nonneg_left hd hr.le]
  have hquad : β / (h : ℝ) * (S.card : ℝ) ^ 2 ≤ orderedAdjCount (pairGraph pool 1) S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh', mul_comm _ (h : ℝ)]
    exact hmass
  have hSn : (S.card : ℝ) ≤ n := by exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin n))
  exact (quartic_le_quadratic (div_pos hβ hh').le (Nat.cast_nonneg _) hn' hSn).trans hquad

end Erdos713.Dir20

/- # Lifting cliques of directed pools to seeds -/

namespace Erdos713.Dir20

open Erdos713.Codegree Finset SimpleGraph
open scoped Classical

/-- Choose distinct representatives outside `R`, putting the first representative
outside both `R` and the image of the recursively chosen representatives. -/
private theorem greedy_fin {W : Type*} (R : Finset W) (n : ℕ) (L : Fin n → Finset W)
    (hL : ∀ i, R.card + n ≤ (L i).card) :
    ∃ g : Fin n ↪ W, ∀ i, g i ∈ L i ∧ g i ∉ R := by
  induction n with
  | zero => exact ⟨.ofIsEmpty, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (fun i ↦ L i.succ) (fun i ↦ Nat.le_of_succ_le (hL i.succ))
    have hused : (R ∪ univ.map g).card ≤ R.card + n := by
      simpa only [card_map, card_univ, Fintype.card_fin] using card_union_le R (univ.map g)
    obtain ⟨x, hx, hfresh⟩ := exists_mem_notMem_of_card_lt_card
      (hused.trans_lt (Nat.lt_of_succ_le (hL 0)))
    have hxg : x ∉ Set.range g := by
      rintro ⟨i, rfl⟩
      exact hfresh (mem_union_right _ (mem_map_of_mem g (mem_univ i)))
    refine ⟨Fin.Embedding.cons g hxg, Fin.cases ?_ (fun i ↦ ?_)⟩
    · exact ⟨hx, fun h ↦ hfresh (mem_union_left _ h)⟩
    · exact hg i

/-- Reindex the greedy choice by any finite type, including the empty type. -/
private theorem greedy_avoiding {I W : Type*} [Fintype I] (R : Finset W) (L : I → Finset W)
    (hL : ∀ i, R.card + Fintype.card I ≤ (L i).card) :
    ∃ g : I ↪ W, ∀ i, g i ∈ L i ∧ g i ∉ R := by
  let e := Fintype.equivFin I
  obtain ⟨g, hg⟩ := greedy_fin R _ (fun j ↦ L (e.symm j)) (fun j ↦ hL (e.symm j))
  exact ⟨e.toEmbedding.trans g, fun i ↦ by simpa using hg (e i)⟩

variable {P T V : Type*} [Fintype P] [Fintype T]

/-- A heavy clique leaves room to choose one new port per cross pair even after
all clique vertices and all previous ports have been excluded. -/
theorem seed_of_not_cliqueFree (k h : ℕ) (hk : Fintype.card (P ⊕ T) ≤ k)
    (hh : k + Fintype.card (P × T) ≤ h) (U : V → Finset V)
    (hc : ¬(pairGraph U h).CliqueFree k) : HasSeed P T U := by
  obtain ⟨c⟩ := (not_cliqueFree_iff_top_isContained k).1 hc
  let e := (Fintype.equivFin (P ⊕ T)).toEmbedding.trans (Fin.castLEEmb hk)
  let root := e.trans c.toEmbedding
  let L (m : P × T) := U (root (.inl m.1)) ∩ U (root (.inr m.2))
  have hL (m : P × T) : h ≤ (L m).card := by
    have hne : e (.inl m.1) ≠ e (.inr m.2) := e.injective.ne (by simp)
    exact ((pairGraph_adj ..).1 (c.toHom.map_adj
      (show (completeGraph (Fin k)).Adj _ _ from hne))).2
  obtain ⟨g, hg⟩ := greedy_avoiding (univ.map c.toEmbedding) L (fun m ↦ by
    simpa only [card_map, card_univ, Fintype.card_fin] using hh.trans (hL m))
  refine ⟨root, g, ?_, fun p t ↦ mem_inter.1 (hg (p, t)).1⟩
  intro a m he
  apply (hg m).2
  rw [← he]
  exact mem_map_of_mem c.toEmbedding (mem_univ (e a))

variable [Fintype V]

/-- In a clean clique, a port adjacent to two roots cannot be adjacent to a
third. Thus any choices from the cross-pair intersections are distinct, and
nonadjacency of the roots keeps every port off the roots. -/
theorem seed_of_clean_clique {k : ℕ} {U : V → Finset V} {G : SimpleGraph V}
    [G.LocallyFinite] {X : Finset V} {f : Fin k → V}
    (hk : Fintype.card (P ⊕ T) ≤ k) (hU : ∀ x, U x ⊆ G.neighborFinset x)
    (hf : f ∈ orderedCliques (pairGraph U 1) k X)
    (hbr : ∀ i j, ¬G.Adj (f i) (f j))
    (htr : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ w,
      ¬(G.Adj (f i) w ∧ G.Adj (f j) w ∧ G.Adj (f l) w)) : HasSeed P T U := by
  have hclique := ((mem_orderedCliques ..).1 hf).2
  have hfinj : Function.Injective f := by
    intro i j he
    by_contra hne
    exact (hclique hne).ne he
  let e := (Fintype.equivFin (P ⊕ T)).toEmbedding.trans (Fin.castLEEmb hk)
  let root : P ⊕ T ↪ V := e.trans ⟨f, hfinj⟩
  have hcommon (m : P × T) : (U (root (.inl m.1)) ∩ U (root (.inr m.2))).Nonempty := by
    have hne : e (.inl m.1) ≠ e (.inr m.2) := e.injective.ne (by simp)
    exact card_pos.1 (((pairGraph_adj ..).1 (hclique hne)).2)
  choose g hg using hcommon
  have hmem (m : P × T) := mem_inter.1 (hg m)
  have hadj (m : P × T) : G.Adj (root (.inl m.1)) (g m) ∧ G.Adj (root (.inr m.2)) (g m) :=
    ⟨(G.mem_neighborFinset ..).1 (hU _ (hmem m).1), (G.mem_neighborFinset ..).1 (hU _ (hmem m).2)⟩
  have ends (m : P × T) (a : P ⊕ T) (ha : G.Adj (root a) (g m)) :
      a = .inl m.1 ∨ a = .inr m.2 := by
    by_contra! h
    have hne : e (.inl m.1) ≠ e (.inr m.2) := e.injective.ne (by simp)
    exact htr _ _ _ hne (e.injective.ne h.2.symm) (e.injective.ne h.1.symm) (g m)
      ⟨(hadj m).1, (hadj m).2, ha⟩
  have ginj : Function.Injective g := by
    intro m n he
    have ha := hadj m
    rw [he] at ha
    exact Prod.ext (by simpa using ends n (.inl m.1) ha.1) (by simpa using ends n (.inr m.2) ha.2)
  refine ⟨root, ⟨g, ginj⟩, ?_, fun p t ↦ hmem (p, t)⟩
  intro a m he
  apply hbr (e (.inl m.1)) (e a)
  change G.Adj (root (.inl m.1)) (root a)
  rw [he]
  exact (hadj m).1

end Erdos713.Dir20

/- # Directional complete-subdivision extraction. -/
namespace Erdos713.Dir20
open Erdos713.Codegree Filter SimpleGraph Finset
open scoped Classical

/-- At positive `n√n` many incidences, bounded vertex degrees force every fixed
complete bipartite 1-subdivision with the branch vertices prescribed on the row side.
The allowed sets `U` may be arbitrary subfamilies of the original neighborhoods. -/
theorem oriented_sub_seed (P T : Type*) [Fintype P] [Fintype T]
    (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [G.LocallyFinite],
    (∀ x, (G.degree x : ℝ) ≤ K * Real.sqrt n) → ∀ U : Fin n → Finset (Fin n),
    (∀ a, U a ⊆ G.neighborFinset a) →
    ε * n * Real.sqrt n ≤ ∑ a, ((U a).card : ℝ) → HasSeed P T U := by
  let k := Fintype.card (P ⊕ T) + 3
  let h := k + Fintype.card (P × T)
  have hk : 3 ≤ k := by dsimp only [k]; omega
  have hh : 1 ≤ h := by dsimp only [h]; omega
  have hc : Fintype.card (P ⊕ T) ≤ k := by dsimp [k]; omega
  obtain ⟨η,hη,a,ha,hM⟩ := directional_mass k h (by omega) hh K ε hK hε
  obtain ⟨ρ,hρ,τ,hτ,hD⟩ := dense_clique_count k η a hη ha
  filter_upwards [hM ρ hρ, clean_of_many k hk K τ hK hτ, eventually_gt_atTop 0] with n hM hbad hn
  intro G inst hdeg U hU hsum
  by_cases H : (pairGraph U h).CliqueFree k
  · have hmax (x : Fin n) : ((U x).card : ℝ) ≤ K * Real.sqrt n := by
      exact (Nat.cast_le.mpr ((card_le_card (hU x)).trans_eq (G.card_neighborFinset_eq_degree x))).trans (hdeg x)
    obtain ⟨X,hX,hloc⟩ := hM U hmax hsum H
    have hn' := hD (pairGraph U 1) X (by simpa using hn) (by simpa using hX) hloc
    simp only [Fintype.card_fin] at hn'
    obtain ⟨f,hf,hbr,htr⟩ := hbad G hdeg _ hn'
    exact seed_of_clean_clique hc hU hf hbr htr
  · exact seed_of_not_cliqueFree k h hc le_rfl U H

end Erdos713.Dir20
