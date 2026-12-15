import Submission.Erdos74Independent
import Mathlib.Data.Sym.NatCard
import Lean.Util.CollectAxioms

/-!
# The complete-graph profile for Erdős problem 74

This develops an infinite-chromatic partial result independently of the two
sorry-backed declarations in `Submission.Spec`.
-/

open Filter SimpleGraph

namespace Complete74

/-- The number of edges inside the two parts of a balanced partition. -/
def balanced (n : ℕ) : ℕ := (n / 2).choose 2 + (n - n / 2).choose 2

/-- The claimed profile, including at zero (natural subtraction). -/
def profile (n : ℕ) : ℕ := (n - 1) ^ 2 / 4

/-- The number of pairs is the sum of within-part and cross-part pairs. -/
lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega,
      Nat.choose_succ_succ', Nat.choose_one_right, ih,
      Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [Nat.mul_succ, Nat.reduceAdd]
    omega

lemma balanced_product_max (a b : ℕ) :
    a * b ≤ ((a + b) / 2) * ((a + b) - (a + b) / 2) := by
  let q := (a + b) / 2
  let r := (a + b) % 2
  have hr : r < 2 := Nat.mod_lt _ (by decide)
  have hq : a + b = 2 * q + r := by
    dsimp [q, r]
    omega
  have hd : (a + b) - (a + b) / 2 = q + r := by
    dsimp [q, r] at *
    omega
  have hs : 4 * a * b ≤ (a + b) ^ 2 := four_mul_le_sq_add a b
  change a * b ≤ q * ((a + b) - (a + b) / 2)
  rw [hd]
  rcases (show r = 0 ∨ r = 1 by omega) with h0 | h1
  · rw [h0, add_zero] at hq ⊢
    nlinarith [hs]
  · rw [h1] at hq ⊢
    nlinarith [hs]

lemma balanced_min (a b : ℕ) :
    balanced (a + b) ≤ a.choose 2 + b.choose 2 := by
  have hp := balanced_product_max a b
  have hs := choose_two_add a b
  have ht := choose_two_add ((a + b) / 2) ((a + b) - (a + b) / 2)
  have hsum : (a + b) / 2 + ((a + b) - (a + b) / 2) = a + b := by omega
  rw [hsum, hs] at ht
  dsimp [balanced]
  omega

lemma twice_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.choose_succ_right_eq n 1
  simpa [Nat.choose_one_right, Nat.mul_comm] using h

lemma balanced_eq_profile (n : ℕ) : balanced n = profile n := by
  by_cases hn : n = 0
  · simp [hn, balanced, profile]
  let q := n / 2
  let r := n % 2
  have hr : r < 2 := Nat.mod_lt _ (by decide)
  have hq : n = 2 * q + r := by dsimp [q, r]; omega
  have hd : n - n / 2 = q + r := by dsimp [q, r] at *; omega
  have hc := twice_choose_two q
  have hc' := twice_choose_two (q + r)
  have hfloor1 : profile n * 4 ≤ (n - 1) ^ 2 := by
    exact Nat.div_mul_le_self _ _
  have hfloor2 : (n - 1) ^ 2 < (profile n + 1) * 4 := by
    dsimp [profile]
    omega
  dsimp only [balanced]
  change q.choose 2 + (n - n / 2).choose 2 = profile n
  rw [hd]
  rcases (show r = 0 ∨ r = 1 by omega) with h0 | h1
  · rw [h0, add_zero] at hq hc' ⊢
    have hqp : 1 ≤ q := by omega
    have hqsub : q - 1 + 1 = q := by omega
    have hnsub : n - 1 + 1 = n := by omega
    nlinarith [hfloor1, hfloor2]
  · rw [h1] at hq hc' ⊢
    have hnsub : n - 1 + 1 = n := by omega
    have hqsub : q + 1 - 1 = q := by omega
    by_cases hq0 : q = 0
    · have hn1 : n = 1 := by omega
      simp [hq0, profile, hn1]
    · have hqsub' : q - 1 + 1 = q := by omega
      nlinarith [hfloor1, hfloor2]

/-- The unordered pairs of distinct points contained in a set. -/
def pairsWithin {α : Type*} (S : Set α) : Set (Sym2 α) :=
  S.sym2 ∩ Sym2.diagSetᶜ

@[simp] lemma mk_mem_pairsWithin {α : Type*} (S : Set α) (x y : α) :
    s(x, y) ∈ pairsWithin S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  simp [pairsWithin, Set.mk_mem_sym2_iff, and_assoc]

lemma pairsWithin_eq_image {α : Type*} (S : Set α) :
    pairsWithin S =
      Sym2.map (fun x : S => (x : α)) '' (Sym2.diagSetᶜ : Set (Sym2 S)) := by
  ext e
  constructor
  · intro he
    induction e using Sym2.ind with
    | h x y =>
      rw [mk_mem_pairsWithin] at he
      refine ⟨s((⟨x, he.1⟩ : S), (⟨y, he.2.1⟩ : S)), ?_, rfl⟩
      simpa only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff,
        Subtype.mk.injEq] using he.2.2
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h x y =>
      simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at he
      rw [Sym2.map_mk, mk_mem_pairsWithin]
      exact ⟨x.property, y.property, fun h => he (Subtype.ext h)⟩

lemma pairsWithin_ncard {α : Type*} (S : Set α) :
    (pairsWithin S).ncard = S.ncard.choose 2 := by
  rw [pairsWithin_eq_image, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), Sym2.ncard_diagSet_compl,
    Nat.card_coe_set_eq]

lemma pairsWithin_finite {α : Type*} {S : Set α} (hS : S.Finite) :
    (pairsWithin S).Finite := by
  let : Finite S := hS
  rw [pairsWithin_eq_image]
  exact (Set.toFinite _).image _

lemma pairsWithin_disjoint {α : Type*} {S T : Set α} (hST : Disjoint S T) :
    Disjoint (pairsWithin S) (pairsWithin T) := by
  apply Set.disjoint_left.mpr
  intro e heS heT
  induction e using Sym2.ind with
  | h x y =>
    rw [mk_mem_pairsWithin] at heS heT
    exact Set.disjoint_left.mp hST heS.1 heT.1

/-- All monochromatic pairs in a partition and their exact cardinality. -/
def partitionPairs {α : Type*} (S : Set α) : Set (Sym2 α) :=
  pairsWithin S ∪ pairsWithin Sᶜ

lemma partitionPairs_ncard {α : Type*} [Finite α] (S : Set α) :
    (partitionPairs S).ncard = S.ncard.choose 2 + (Sᶜ).ncard.choose 2 := by
  rw [partitionPairs, Set.ncard_union_eq
    (pairsWithin_disjoint disjoint_compl_right)
    (pairsWithin_finite (Set.toFinite S)) (pairsWithin_finite (Set.toFinite Sᶜ)),
    pairsWithin_ncard, pairsWithin_ncard]

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Given a partition of the vertex set of a subgraph, delete exactly those
edges of the subgraph whose endpoints lie in the same part. -/
def partitionDeletions (A : G.Subgraph) (S : Set A.verts) : Set (Sym2 V) :=
  A.edgeSet ∩ Sym2.map (fun x : A.verts => (x : V)) '' partitionPairs S

lemma partitionDeletions_subset (A : G.Subgraph) (S : Set A.verts) :
    partitionDeletions A S ⊆ A.edgeSet := Set.inter_subset_left

/-- The specified partition explicitly colors the graph after this deletion. -/
lemma partitionDeletions_bipartite (A : G.Subgraph) (S : Set A.verts) :
    (A.deleteEdges (partitionDeletions A S)).coe.IsBipartite := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ S then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy hcol
  change A.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ partitionDeletions A S at hxy
  have hne : x ≠ y := by
    intro h
    exact (G.ne_of_adj (A.adj_sub hxy.1)) (congrArg Subtype.val h)
  apply hxy.2
  refine ⟨Subgraph.mem_edgeSet.mpr hxy.1, ?_⟩
  refine ⟨s(x, y), ?_, rfl⟩
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact Set.mem_union_left _ ((mk_mem_pairsWithin S x y).mpr ⟨hx, hy, hne⟩)
  · change (if x ∈ S then (0 : Fin 2) else 1) =
      (if y ∈ S then (0 : Fin 2) else 1) at hcol
    rw [if_pos hx, if_neg hy] at hcol
    exact (by decide : (0 : Fin 2) ≠ 1) hcol |>.elim
  · change (if x ∈ S then (0 : Fin 2) else 1) =
      (if y ∈ S then (0 : Fin 2) else 1) at hcol
    rw [if_neg hx, if_pos hy] at hcol
    exact (by decide : (1 : Fin 2) ≠ 0) hcol |>.elim
  · exact Set.mem_union_right _ ((mk_mem_pairsWithin Sᶜ x y).mpr ⟨hx, hy, hne⟩)

lemma partitionDeletions_card_le (A : G.Subgraph) (hfin : A.verts.Finite)
    (S : Set A.verts) :
    (partitionDeletions A S).ncard ≤ (partitionPairs S).ncard := by
  let : Finite A.verts := hfin
  have hfinite : (Sym2.map (fun x : A.verts => (x : V)) '' partitionPairs S).Finite :=
    (Set.toFinite _).image _
  calc
    (partitionDeletions A S).ncard ≤
        (Sym2.map (fun x : A.verts => (x : V)) '' partitionPairs S).ncard :=
      Set.ncard_le_ncard Set.inter_subset_right hfinite
    _ = (partitionPairs S).ncard := Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective)

/-- A balanced partition gives a concrete finite bipartizing deletion set of
at most `⌊(n-1)^2/4⌋` edges, for *every* finite-vertex subgraph. -/
theorem balanced_partition_deletion (A : G.Subgraph) (hfin : A.verts.Finite) :
    ∃ S : Set A.verts, S.ncard = A.verts.ncard / 2 ∧
      (partitionDeletions A S).Finite ∧ partitionDeletions A S ⊆ A.edgeSet ∧
      (A.deleteEdges (partitionDeletions A S)).coe.IsBipartite ∧
      (partitionDeletions A S).ncard ≤ (A.verts.ncard - 1) ^ 2 / 4 := by
  classical
  let : Finite A.verts := hfin
  have hle : Nat.card A.verts / 2 ≤ (Set.univ : Set A.verts).ncard := by
    simp only [Set.ncard_univ]
    omega
  obtain ⟨S, _, hcard⟩ := Set.exists_subset_card_eq hle
  have hc : (Sᶜ).ncard = Nat.card A.verts - Nat.card A.verts / 2 := by
    rw [Set.ncard_compl S (Set.toFinite _) (Set.toFinite _), hcard]
  refine ⟨S, ?_, (Independent74.edge_set_finite A hfin).subset
    (partitionDeletions_subset A S), partitionDeletions_subset A S,
    partitionDeletions_bipartite A S, ?_⟩
  · simpa only [Nat.card_coe_set_eq] using hcard
  · change (partitionDeletions A S).ncard ≤ profile A.verts.ncard
    calc
      (partitionDeletions A S).ncard ≤ (partitionPairs S).ncard :=
        partitionDeletions_card_le A hfin S
      _ = balanced (Nat.card A.verts) := by
        rw [partitionPairs_ncard, hcard, hc]
        rfl
      _ = profile A.verts.ncard := by rw [balanced_eq_profile, Nat.card_coe_set_eq]

/-- Consequently, every finite subgraph has distance at most the profile. -/
theorem subgraph_min_le_profile (A : G.Subgraph) (hfin : A.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ profile A.verts.ncard := by
  obtain ⟨S, _, _, hsub, hbip, hcard⟩ := balanced_partition_deletion A hfin
  have hmem : (partitionDeletions A S).ncard ∈
      Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
    ⟨partitionDeletions A S, hsub, hbip, rfl⟩
  exact (Nat.sInf_le hmem).trans hcard

/-- This upper bound holds for *every* graph and all `n`, even when there are
no `n`-vertex subgraphs. -/
theorem max_subgraph_le_profile (G : SimpleGraph V) (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ profile n := by
  apply csSup_le'
  rintro _ ⟨A, hcard, hfin, rfl⟩
  simpa only [hcard] using subgraph_min_le_profile A hfin

/-- In a complete subgraph, a two-coloring after deletion forces every pair
in either color class to have been deleted.  Counting those pairs and
minimizing over the two class sizes gives the matching lower bound. -/
theorem complete_subgraph_min_ge_profile (A : G.Subgraph) (hfin : A.verts.Finite)
    (hcomplete : ∀ x y : A.verts, x ≠ y → A.Adj x.1 y.1) :
    profile A.verts.ncard ≤ Erdos74.SimpleGraph.minEdgeDistToBipartite A := by
  classical
  let : Finite A.verts := hfin
  obtain ⟨E, hEfin, _, hbip, hEeq⟩ := Independent74.min_attained A hfin
  obtain ⟨col⟩ := hbip
  let S : Set A.verts := {x | col x = 0}
  have hsum : S.ncard + (Sᶜ).ncard = A.verts.ncard := by
    simpa only [Nat.card_coe_set_eq] using
      (Set.ncard_add_ncard_compl S (Set.toFinite _) (Set.toFinite _))
  have hforced :
      (Sym2.map (fun x : A.verts => (x : V)) '' partitionPairs S) ⊆ E := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h x y =>
      rw [Sym2.map_mk]
      have hpair : x ≠ y ∧ col x = col y := by
        rcases he with hx | hx
        · rw [mk_mem_pairsWithin] at hx
          have hx0 : col x = 0 := hx.1
          have hy0 : col y = 0 := hx.2.1
          exact ⟨hx.2.2, hx0.trans hy0.symm⟩
        · rw [mk_mem_pairsWithin] at hx
          have hx0 : col x ≠ 0 := hx.1
          have hy0 : col y ≠ 0 := hx.2.1
          exact ⟨hx.2.2,
            (Fin.eq_one_of_ne_zero (col x) hx0).trans
              (Fin.eq_one_of_ne_zero (col y) hy0).symm⟩
      by_contra hnot
      have hxy : (A.deleteEdges E).coe.Adj x y := by
        change A.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ E
        exact ⟨hcomplete x y hpair.1, hnot⟩
      exact col.valid hxy hpair.2
  have hcard_le : (partitionPairs S).ncard ≤ E.ncard := by
    calc
      (partitionPairs S).ncard =
          (Sym2.map (fun x : A.verts => (x : V)) '' partitionPairs S).ncard := by
        symm
        exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      _ ≤ E.ncard := Set.ncard_le_ncard hforced hEfin
  calc
    profile A.verts.ncard = balanced A.verts.ncard := (balanced_eq_profile _).symm
    _ = balanced (S.ncard + (Sᶜ).ncard) := by rw [hsum]
    _ ≤ S.ncard.choose 2 + (Sᶜ).ncard.choose 2 := balanced_min _ _
    _ = (partitionPairs S).ncard := (partitionPairs_ncard S).symm
    _ ≤ E.ncard := hcard_le
    _ = Erdos74.SimpleGraph.minEdgeDistToBipartite A := hEeq

/-- The minimum for a finite complete subgraph is precisely the balanced cost. -/
theorem complete_subgraph_min_eq_profile (A : G.Subgraph) (hfin : A.verts.Finite)
    (hcomplete : ∀ x y : A.verts, x ≠ y → A.Adj x.1 y.1) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A = profile A.verts.ncard :=
  le_antisymm (subgraph_min_le_profile A hfin)
    (complete_subgraph_min_ge_profile A hfin hcomplete)

/-- The exact profile of an infinite complete graph, including `n = 0`. -/
theorem infinite_complete_profile (V : Type u) [Infinite V] (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊤ : SimpleGraph V) n =
      (n - 1) ^ 2 / 4 := by
  change Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
    (⊤ : SimpleGraph V) n = profile n
  apply le_antisymm (max_subgraph_le_profile _ _)
  obtain ⟨S, _, hfin, hcard⟩ :=
    (Set.infinite_univ : (Set.univ : Set V).Infinite).exists_subset_ncard_eq n
  let A : (⊤ : SimpleGraph V).Subgraph := (⊤ : (⊤ : SimpleGraph V).Subgraph).induce S
  have hcomplete : ∀ x y : A.verts, x ≠ y → A.Adj x.1 y.1 := by
    intro x y hne
    change x.1 ∈ S ∧ y.1 ∈ S ∧ (⊤ : SimpleGraph V).Adj x.1 y.1
    exact ⟨x.2, y.2, fun h => hne (Subtype.ext h)⟩
  have hAcard : A.verts.ncard = n := hcard
  have hAfin : A.verts.Finite := hfin
  calc
    profile n = profile A.verts.ncard := by rw [hAcard]
    _ ≤ Erdos74.SimpleGraph.minEdgeDistToBipartite A :=
      complete_subgraph_min_ge_profile A hAfin hcomplete
    _ ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊤ : SimpleGraph V) n := by
      simpa only [hAcard] using Independent74.min_le_max A hAfin

/-- For this fixed complete graph, domination of the profile is also necessary,
not merely sufficient. -/
theorem infinite_complete_bound_iff (V : Type u) [Infinite V] (f : ℕ → ℕ) :
    (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (⊤ : SimpleGraph V) n ≤ f n) ↔
    (∀ n, (n - 1) ^ 2 / 4 ≤ f n) := by
  simp only [infinite_complete_profile]

/-- A genuine infinite-chromatic witness whenever `f` dominates the exact
complete-graph profile.  This is a partial result, not Erdős 74 for arbitrary
functions tending to infinity. -/
theorem infinite_chromatic_on_nat_of_profile (f : ℕ → ℕ)
    (hf : ∀ n, (n - 1) ^ 2 / 4 ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = ⊤ ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  refine ⟨⊤, chromaticNumber_top_eq_top_of_infinite ℕ, ?_⟩
  intro n
  rw [infinite_complete_profile ℕ n]
  exact hf n

/-- The same result in every vertex universe, as in the specification. -/
theorem infinite_chromatic_of_profile (f : ℕ → ℕ)
    (hf : ∀ n, (n - 1) ^ 2 / 4 ≤ f n) :
    ∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  refine ⟨ULift.{u} ℕ, ⊤, chromaticNumber_top_eq_top_of_infinite _, ?_⟩
  intro n
  rw [infinite_complete_profile]
  exact hf n

/-- The profile is nondecreasing and diverges. -/
lemma profile_mono : Monotone profile := by
  intro m n hmn
  dsimp [profile]
  gcongr

lemma profile_tendsto : Tendsto profile atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro k
  refine ⟨4 * k + 1, ?_⟩
  intro n hn
  have hbase : k ≤ profile (4 * k + 1) := by
    have heq : profile (4 * k + 1) = 4 * k ^ 2 := by
      dsimp [profile]
      have hsq : (4 * k) ^ 2 = (4 * k ^ 2) * 4 := by ring
      rw [hsq]
      simp
    rw [heq]
    cases k with
    | zero => simp
    | succ k => nlinarith
  exact hbase.trans (profile_mono hn)

/-- Any function dominating the profile automatically meets the limit
hypothesis in the original question. -/
lemma dominates_profile_tendsto (f : ℕ → ℕ) (hf : ∀ n, profile n ≤ f n) :
    Tendsto f atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro k
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp profile_tendsto k
  exact ⟨N, fun n hn => (hN n hn).trans (hf n)⟩

/-- The domination hypothesis is strictly stronger than divergence: even the
identity function, which tends to infinity, fails it (already at `8`). -/
lemma identity_does_not_dominate_profile :
    ¬ ∀ n : ℕ, (n - 1) ^ 2 / 4 ≤ n := by
  intro h
  have h8 := h 8
  norm_num at h8

theorem divergent_without_profile_domination :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ¬ ∀ n, (n - 1) ^ 2 / 4 ≤ f n :=
  ⟨id, tendsto_id, identity_does_not_dominate_profile⟩

end Complete74

/- Check every declaration in this module's namespace, not just the exported
results.  In particular, `sorryAx` and the two sorry-backed specification
assertions are not allowed dependencies. -/
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if Name.isPrefixOf `Complete74 name then names.push name else names
  unless !declarations.isEmpty do
    throwError "No Complete74 declarations found for the axiom audit"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Complete74 axiom audit passed for {declarations.size} declarations."

#print axioms Complete74.balanced_eq_profile
#print axioms Complete74.balanced_partition_deletion
#print axioms Complete74.max_subgraph_le_profile
#print axioms Complete74.complete_subgraph_min_eq_profile
#print axioms Complete74.infinite_complete_profile
#print axioms Complete74.infinite_complete_bound_iff
#print axioms Complete74.infinite_chromatic_on_nat_of_profile
#print axioms Complete74.infinite_chromatic_of_profile
#print axioms Complete74.dominates_profile_tendsto
#print axioms Complete74.divergent_without_profile_domination

