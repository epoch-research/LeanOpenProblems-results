import Submission.TokenPath
import Submission.TerminalCleanup
import Submission.ColoredLift.Assembly

/-!
# Actual terminal cleanup in finitely many creation bins

Each rank-filtered store is cleaned by
`TerminalCleanup.supported_store_hasDecomposition`, using the original
`TokenPath.PathData.walk` and its exact immutable resource footprint. The
resulting edge-disjoint graphs are then combined into one exact decomposition.
No cleanup callback, finite token type, inhabited token type, or disjointness
of vertex supports is assumed. The finite bin family and the store may be empty.

All declarations in this module belong to `GroupedTokenCleanup5`. The existing
`ColoredLift.HasDecomposition` predicate is used without alteration.
-/

namespace GroupedTokenCleanup5

set_option autoImplicit false

open SimpleGraph
open scoped BigOperators

variable {V T I E : Type*} {G : SimpleGraph V} {l : ℕ}

open scoped Classical in
/-- The stored indexed path is exactly a terminal-cleanup token path. -/
theorem pathData_isTokenPath (D : TokenPath.PathData G T l) (t : T) :
    TerminalCleanup.IsTokenPath (D.walk t) (D.labels t) (D.resources t) l := by
  refine ⟨D.walk_isPath t, (D.walk_length t).le, ?_, ?_⟩
  · intro x hx hx0 hxl
    exact D.walk_internal_mem_labels t hx hx0 hxl
  · ext e
    rw [← D.walk_edges_toFinset t]
    simp only [SimpleGraph.Walk.mem_edgeSet, Finset.mem_coe, List.mem_toFinset]

open scoped Classical in
/-- Finite exact graph combination, with no assumptions about vertex supports.
Only disjoint physical edge sets are required. This also handles an empty family. -/
theorem exists_hasDecomposition_biUnion [Fintype V] [DecidableEq V]
    (J : Finset I) (resources : I → Finset (Sym2 V)) (budget : I → ℕ)
    (hlocal : ∀ j ∈ J, ∃ Q : SimpleGraph V,
      Q.edgeSet = (resources j : Set (Sym2 V)) ∧
        ColoredLift.HasDecomposition Q (budget j))
    (hdis : (J : Set I).PairwiseDisjoint resources) :
    ∃ Q : SimpleGraph V, Q.edgeSet = (J.biUnion resources : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition Q (∑ j ∈ J, budget j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨⊥, by simp, ?_⟩
    simpa [SimpleGraph.edgeFinset] using
      ColoredLift.hasDecomposition_singleEdges (⊥ : SimpleGraph V)
  | @insert j J hj ih =>
    obtain ⟨Qj, hej, hdj⟩ := hlocal j (Finset.mem_insert_self j J)
    obtain ⟨QR, heR, hdR⟩ := ih
      (fun k hk => hlocal k (Finset.mem_insert_of_mem hk))
      (hdis.subset (by intro k hk; exact Finset.mem_insert_of_mem hk))
    have hcross : Disjoint (resources j) (J.biUnion resources) := by
      apply (Finset.disjoint_biUnion_right _ _ _).mpr
      intro k hk
      exact hdis (Finset.mem_insert_self j J) (Finset.mem_insert_of_mem hk)
        (by intro h; exact hj (h ▸ hk))
    have hgraphs : Disjoint Qj QR := by
      apply SimpleGraph.disjoint_edgeSet.mp
      rw [hej, heR]
      exact Finset.disjoint_coe.mpr hcross
    refine ⟨Qj ⊔ QR, ?_, ?_⟩
    · rw [SimpleGraph.edgeSet_sup, hej, heR, Finset.biUnion_insert, Finset.coe_union]
    · simpa only [Finset.sum_insert hj] using
        hdj.union hdR le_sup_left le_sup_right hgraphs rfl

open scoped Classical in
/-- Distinct creation ranks give disjoint groups, including empty groups. -/
theorem rank_filters_pairwise [DecidableEq I] (stored : Finset T) (rank : T → I) :
    Pairwise (fun i j => Disjoint (stored.filter (fun t => rank t = i))
      (stored.filter (fun t => rank t = j))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro t hi hj
  exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

open scoped Classical in
/-- A finite family containing every stored rank covers the store exactly. -/
theorem biUnion_rank_filters [DecidableEq T] [DecidableEq I] (stored : Finset T) (J : Finset I) (rank : T → I)
    (hrank : ∀ t ∈ stored, rank t ∈ J) :
    J.biUnion (fun j => stored.filter (fun t => rank t = j)) = stored := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨j, _, ht, _⟩
    exact ht
  · intro ht
    exact ⟨rank t, hrank t ht, ht, rfl⟩

open scoped Classical in
/-- Exact token count across arbitrary finitely many creation bins. -/
theorem sum_rank_filter_card [DecidableEq I] (stored : Finset T) (J : Finset I) (rank : T → I)
    (hrank : ∀ t ∈ stored, rank t ∈ J) :
    (∑ j ∈ J, (stored.filter (fun t => rank t = j)).card) = stored.card := by
  rw [← Finset.card_biUnion (fun _ _ _ _ hij => rank_filters_pairwise stored rank hij),
    biUnion_rank_filters stored J rank hrank]

open scoped Classical in
/-- The grouped physical ledger is exactly the ungrouped original ledger. -/
theorem biUnion_rank_resources [DecidableEq I] [DecidableEq E] (stored : Finset T) (J : Finset I) (rank : T → I)
    (resources : T → Finset E) (hrank : ∀ t ∈ stored, rank t ∈ J) :
    J.biUnion (fun j => (stored.filter (fun t => rank t = j)).biUnion resources) =
      stored.biUnion resources := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨j, _, t, ⟨ht, _⟩, he⟩
    exact ⟨t, ht, he⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨rank t, hrank t ht, t, ⟨ht, rfl⟩, he⟩

open scoped Classical in
/-- Pairwise-disjoint stored resources remain disjoint after grouping by rank.
Terminals and internal vertices may overlap between different bins. -/
theorem rank_resources_pairwise [DecidableEq I] [DecidableEq E] (stored : Finset T) (rank : T → I)
    (resources : T → Finset E) (hdis : (stored : Set T).PairwiseDisjoint resources) :
    Pairwise (fun i j =>
      Disjoint ((stored.filter (fun t => rank t = i)).biUnion resources)
        ((stored.filter (fun t => rank t = j)).biUnion resources)) := by
  intro i j hij
  apply (Finset.disjoint_biUnion_left _ _ _).mpr
  intro t ht
  apply (Finset.disjoint_biUnion_right _ _ _).mpr
  intro u hu
  obtain ⟨ht, hti⟩ := Finset.mem_filter.mp ht
  obtain ⟨hu, huj⟩ := Finset.mem_filter.mp hu
  exact hdis ht hu (by
    intro htu
    apply hij
    simpa only [htu, huj] using hti.symm)

open scoped Classical in
/-- Single-bin application of actual terminal cleanup to `PathData`.
The label size is exactly `l - 1`, hence the coefficient is `l * (l + 1)`. -/
theorem supported_pathData_hasDecomposition [Fintype V] [dV : DecidableEq V]
    (D : TokenPath.PathData G T l) (stored : Finset T) (terminals : Finset V)
    (cap : ℕ) (hl : 2 ≤ l) (hcap : 3 ≤ cap)
    (hi : Set.InjOn D.key (stored : Set T))
    (hdis : (stored : Set T).PairwiseDisjoint D.resources)
    (hclass : ∀ x : V, (stored.filter (fun t => x ∈ D.labels t)).card ≤ cap)
    (hterm : ∀ t ∈ stored,
      D.path t 0 ∈ terminals ∧ D.path t (Fin.last l) ∈ terminals) :
    ∃ Q : SimpleGraph V, Q.edgeSet = (stored.biUnion D.resources : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition Q
        (stored.card / cap + l * (l + 1) * terminals.card * cap) := by
  -- The upstream API fixes classical instances; transport it to the caller's instance.
  have hdV : dV = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst dV
  have h := TerminalCleanup.supported_store_hasDecomposition stored terminals
    (fun t => D.path t 0) (fun t => D.path t (Fin.last l)) G D.labels D.resources
    (fun t _ => D.walk t) (ell := l) (s := l - 1) hcap
    hi (fun t _ => D.endpoints_ne (by omega) t) hterm
    (fun t _ => pathData_isTokenPath D t)
    (fun t _ => D.labels_nonempty hl t) (fun t _ => D.labels_card_le t) hclass hdis
  have hs : l - 1 + 2 = l + 1 := by omega
  simpa only [hs] using h

open scoped Classical in
/-- Actual terminal cleanup of an arbitrary finite collection of creation bins.
All covers, restrictions, and cross-bin resource-disjointness are proved here;
there is no decomposition or cleanup premise. The index type may be `ℕ`.
Only the ambient vertex type is required to be finite. Decidable equalities for
vertices and bins may be supplied classically; no decision procedure on tokens
is needed. -/
theorem grouped_store_hasDecomposition [Fintype V] [DecidableEq V] [DecidableEq I]
    (D : TokenPath.PathData G T l) (stored : Finset T) (J : Finset I)
    (rank : T → I) (terminals : I → Finset V) (cap : I → ℕ)
    (hl : 2 ≤ l) (hrank : ∀ t ∈ stored, rank t ∈ J)
    (hi : Set.InjOn D.key (stored : Set T))
    (hdis : (stored : Set T).PairwiseDisjoint D.resources)
    (hcap : ∀ j ∈ J, 3 ≤ cap j)
    (hclass : ∀ j ∈ J, ∀ x : V,
      ((stored.filter (fun t => rank t = j)).filter (fun t => x ∈ D.labels t)).card ≤
        cap j)
    (hterm : ∀ t ∈ stored,
      D.path t 0 ∈ terminals (rank t) ∧ D.path t (Fin.last l) ∈ terminals (rank t)) :
    ∃ Q : SimpleGraph V, Q.edgeSet = (stored.biUnion D.resources : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition Q
        (∑ j ∈ J, ((stored.filter (fun t => rank t = j)).card / cap j +
          l * (l + 1) * (terminals j).card * cap j)) := by
  classical
  have hlocal : ∀ j ∈ J, ∃ Q : SimpleGraph V,
      Q.edgeSet = ((stored.filter (fun t => rank t = j)).biUnion D.resources :
        Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition Q
        ((stored.filter (fun t => rank t = j)).card / cap j +
          l * (l + 1) * (terminals j).card * cap j) := by
    intro j hj
    apply supported_pathData_hasDecomposition D (stored.filter (fun t => rank t = j))
      (terminals j) (cap j) hl (hcap j hj)
      (hi.mono (Finset.filter_subset _ _)) (hdis.subset (Finset.filter_subset _ _))
      (hclass j hj)
    intro t ht
    obtain ⟨ht, htr⟩ := Finset.mem_filter.mp ht
    simpa only [htr] using hterm t ht
  obtain ⟨Q, he, hd⟩ := exists_hasDecomposition_biUnion J
    (fun j => (stored.filter (fun t => rank t = j)).biUnion D.resources)
    (fun j => (stored.filter (fun t => rank t = j)).card / cap j +
      l * (l + 1) * (terminals j).card * cap j) hlocal
    (by
      intro i hi j hj hij
      simpa only [Function.onFun] using
        rank_resources_pairwise stored rank D.resources hdis hij)
  refine ⟨Q, ?_, hd⟩
  have hcover := biUnion_rank_resources stored J rank D.resources hrank
  exact he.trans (congrArg (fun s : Finset (Sym2 V) => (s : Set (Sym2 V))) hcover)

open scoped Classical in
/-- Length-four interface: the exact raw natural budget has coefficient `20`. -/
theorem grouped_store_hasDecomposition_four [Fintype V] [DecidableEq V] [DecidableEq I]
    (D : TokenPath.PathData G T 4) (stored : Finset T) (J : Finset I)
    (rank : T → I) (terminals : I → Finset V) (cap : I → ℕ)
    (hrank : ∀ t ∈ stored, rank t ∈ J)
    (hi : Set.InjOn D.key (stored : Set T))
    (hdis : (stored : Set T).PairwiseDisjoint D.resources)
    (hcap : ∀ j ∈ J, 3 ≤ cap j)
    (hclass : ∀ j ∈ J, ∀ x : V,
      ((stored.filter (fun t => rank t = j)).filter (fun t => x ∈ D.labels t)).card ≤
        cap j)
    (hterm : ∀ t ∈ stored,
      D.path t 0 ∈ terminals (rank t) ∧ D.path t (Fin.last 4) ∈ terminals (rank t)) :
    ∃ Q : SimpleGraph V, Q.edgeSet = (stored.biUnion D.resources : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition Q
        (∑ j ∈ J, ((stored.filter (fun t => rank t = j)).card / cap j +
          20 * (terminals j).card * cap j)) := by
  simpa only [show 4 * (4 + 1) = 20 from rfl] using
    grouped_store_hasDecomposition D stored J rank terminals cap (by omega)
      hrank hi hdis hcap hclass hterm

open scoped Classical in
/-- Pass the raw natural cleanup budget to real scalar accounting. The floor
quotients only decrease the bound; this remains true even for a zero cap. -/
theorem sum_cleanup_budget_cast_le (J : Finset I)
    (count terminalCard cap : I → ℕ) (l : ℕ) :
    ((∑ j ∈ J, (count j / cap j + l * (l + 1) * terminalCard j * cap j) : ℕ) : ℝ) ≤
      (∑ j ∈ J, (count j : ℝ) / (cap j : ℝ)) +
        (l : ℝ) * ((l : ℝ) + 1) * ∑ j ∈ J, (terminalCard j : ℝ) * (cap j : ℝ) := by
  rw [Nat.cast_sum]
  calc
    (∑ j ∈ J, ((count j / cap j + l * (l + 1) * terminalCard j * cap j : ℕ) : ℝ)) ≤
        ∑ j ∈ J, ((count j : ℝ) / (cap j : ℝ) +
          (l : ℝ) * ((l : ℝ) + 1) * (terminalCard j : ℝ) * (cap j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      exact add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Length-four real accounting with the exact coefficient used in far absorption. -/
theorem sum_cleanup_budget_four_cast_le (J : Finset I)
    (count terminalCard cap : I → ℕ) :
    ((∑ j ∈ J, (count j / cap j + 20 * terminalCard j * cap j) : ℕ) : ℝ) ≤
      (∑ j ∈ J, (count j : ℝ) / (cap j : ℝ)) +
        20 * ∑ j ∈ J, (terminalCard j : ℝ) * (cap j : ℝ) := by
  simpa only [show 4 * (4 + 1) = 20 from rfl, Nat.cast_ofNat,
    show (4 : ℝ) * (4 + 1) = 20 by norm_num] using
      sum_cleanup_budget_cast_le J count terminalCard cap 4

end GroupedTokenCleanup5
