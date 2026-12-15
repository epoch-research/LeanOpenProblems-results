import Submission.Spec

/-!
# Independently checked partial results for Erdős problem 61

Only `Submission.Spec` is imported.  Its transitive imports provide mathlib and
`FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal`; no other
`Submission` helper is imported.  In particular, none of the proofs below use
either admitted declaration in the specification.

The complete/empty cases are obtained from the elementary off-diagonal Ramsey
bound.  For a forbidden vertex type of order `k`, a uniform exponent valid also
for `k = 0` is `1/(2*(k+1))`, from order `3^(2*(k+1))`.  When `k > 0`, the
stronger exponent `1/(2*k)` works from order `3^(2*k)`.

For induced-P4-free graphs we prove the all-orders product bound
`|V| ≤ indepNum * cliqueNum`, giving exponent `1/2`.  The same all-orders
conclusion is valid for every induced subgraph of P4 as the forbidden graph.

The off-diagonal Ramsey and P4 arguments are extracted and simplified from
`Submission/CliqueFree.lean`, `Submission/CliqueInstances.lean`,
`Submission/Intermediate.lean`, and `Submission/P4Critical.lean`; their helper
modules are not imported.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

open Filter Finset SimpleGraph
open Combinatorics.Diagonal

namespace Erdos61Partial

noncomputable def edgeColorDirect {n : ℕ} (G : SimpleGraph (Fin n))
    (e : Finset (Fin n)) : Bool := by
  classical
  exact decide (∃ x ∈ e, ∃ y ∈ e, G.Adj x y)

theorem edgeColorDirect_pair {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) :
    edgeColorDirect G {x, y} = true ↔ G.Adj x y := by
  classical
  simp only [edgeColorDirect, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, hv, hadj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (G.irrefl hadj).elim
    · exact hadj
    · exact hadj.symm
    · exact (G.irrefl hadj).elim
  · intro hadj
    exact ⟨x, by simp, y, by simp, hadj⟩

/-- The abstract two-color Ramsey property yields the usual graph bounds. -/
theorem ramsey_indep_or_clique {n N s t : ℕ} (G : SimpleGraph (Fin n))
    (hR : HasRamseyProperty N s t) (hsize : N ≤ n) :
    s ≤ G.indepNum ∨ t ≤ G.cliqueNum := by
  classical
  have hW : N ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hsize
  obtain ⟨T, _, hTc, hmono⟩ | ⟨T, _, hTc, hmono⟩ :=
    hR (edgeColorDirect G) Finset.univ hW
  · have hTind : G.IsIndepSet (T : Set (Fin n)) := by
      intro x hx y hy hxy hadj
      have hpair : ({x, y} : Finset (Fin n)) ⊆ T := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hcard : ({x, y} : Finset (Fin n)).card = 2 := by simp [hxy]
      have hf := hmono {x, y} hpair hcard
      have ht := (edgeColorDirect_pair G x y).mpr hadj
      simp [hf] at ht
    left
    simpa [hTc] using hTind.card_le_indepNum
  · have hTclique : G.IsClique (T : Set (Fin n)) := by
      intro x hx y hy hxy
      have hpair : ({x, y} : Finset (Fin n)) ⊆ T := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hcard : ({x, y} : Finset (Fin n)).card = 2 := by simp [hxy]
      exact (edgeColorDirect_pair G x y).mp (hmono {x, y} hpair hcard)
    right
    simpa [hTc] using hTclique.card_le_cliqueNum

/-- A clique-free graph has order strictly below `(α+2)^k`. -/
theorem cliqueFree_card_bound {n k : ℕ} (G : SimpleGraph (Fin n))
    (hfree : G.cliqueNum < k) : n < (G.indepNum + 2) ^ k := by
  let a := G.indepNum
  have hchoose : Nat.choose (a + 1 + k) (a + 1) ≤ (a + 2) ^ k := by
    rw [Nat.choose_symm_add]
    simpa [Nat.add_assoc] using Nat.choose_add_le_add_one_pow (a + 1) k
  have hbase : HasRamseyProperty (Nat.choose (a + 1 + k) (a + 1)) (a + 1) k :=
    hasRamseyProperty_choose (a + 1) k
  have hR : HasRamseyProperty ((a + 2) ^ k) (a + 1) k :=
    HasRamseyProperty.mono hchoose hbase
  by_contra hn
  change ¬ n < (a + 2) ^ k at hn
  have hsize : (a + 2) ^ k ≤ n := by omega
  have hor := ramsey_indep_or_clique G hR hsize
  change a + 1 ≤ a ∨ k ≤ G.cliqueNum at hor
  omega

/-- An explicit constant-one polynomial bound for every clique-free graph. -/
theorem cliqueFree_real_bound {n k : ℕ} (G : SimpleGraph (Fin n))
    (hk : 1 ≤ k) (hfree : G.cliqueNum < k)
    (hn : 3 ^ (2 * k) ≤ n) :
    (n : ℝ) ^ (((2 * k : ℕ) : ℝ)⁻¹) ≤ (G.indepNum : ℝ) := by
  have hnpos : 0 < n := by
    have h3 : 0 < 3 ^ (2 * k) := by positivity
    omega
  letI : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have ha : 1 ≤ G.indepNum := SimpleGraph.indepNum_pos
  have hle : G.indepNum + 2 ≤ 3 * G.indepNum := by omega
  have hlt := cliqueFree_card_bound G hfree
  have hlt' : n < (3 ^ k) * (G.indepNum ^ k) := by
    have hp := Nat.pow_le_pow_left hle k
    have ht : n < (3 * G.indepNum) ^ k := hlt.trans_le hp
    simpa only [mul_pow] using ht
  have hu : (3 ^ k) ^ 2 ≤ n := by
    have heq : (3 ^ k) ^ 2 = 3 ^ (2 * k) := by
      rw [← pow_mul, Nat.mul_comm]
    simpa only [heq] using hn
  have hu0 : 0 < 3 ^ k := by positivity
  have huv : 3 ^ k < G.indepNum ^ k := by nlinarith
  have hmul : (3 ^ k) * (G.indepNum ^ k) ≤ (G.indepNum ^ k) ^ 2 := by
    have hp := Nat.mul_le_mul_right (G.indepNum ^ k) (Nat.le_of_lt huv)
    simpa only [pow_two] using hp
  have hbound : n ≤ G.indepNum ^ (2 * k) := by
    have ht : n ≤ (G.indepNum ^ k) ^ 2 := Nat.le_of_lt (hlt'.trans_le hmul)
    have heq : (G.indepNum ^ k) ^ 2 = G.indepNum ^ (2 * k) := by
      rw [← pow_mul, Nat.mul_comm]
    simpa only [heq] using ht
  have hr : (n : ℝ) ≤ (G.indepNum : ℝ) ^ (2 * k) := by exact_mod_cast hbound
  have hexp : 0 ≤ (((2 * k : ℕ) : ℝ)⁻¹) := by positivity
  have h := Real.rpow_le_rpow (Nat.cast_nonneg n) hr hexp
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega : 2 * k ≠ 0)] at h
  exact h

/-- If the complete graph on α is induced-free, the clique number is less
than the order of α. -/
theorem cliqueNum_lt_of_complete_induced_free {α : Type*} [Fintype α]
    {n : ℕ} (G : SimpleGraph (Fin n))
    (hfree : ¬ ∃ g : α ↪ Fin n, completeGraph α = G.comap g) :
    G.cliqueNum < Fintype.card α := by
  classical
  by_contra hnot
  have hcard : Fintype.card α ≤ G.cliqueNum := by omega
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  have hcardS : Fintype.card α ≤ S.card := by simpa [hS.card_eq] using hcard
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hcardS
  apply hfree
  refine ⟨g, ?_⟩
  ext x y
  change (x ≠ y) ↔ G.Adj (g x) (g y)
  constructor
  · intro hxy
    apply hS.isClique (hg (Set.mem_range_self x)) (hg (Set.mem_range_self y))
    exact g.injective.ne hxy
  · intro hadj hxy
    subst y
    exact G.irrefl hadj

/-- The complementary bound when the independence number is bounded. -/
theorem indepFree_real_bound {n k : ℕ} (G : SimpleGraph (Fin n))
    (hk : 1 ≤ k) (hfree : G.indepNum < k)
    (hn : 3 ^ (2 * k) ≤ n) :
    (n : ℝ) ^ (((2 * k : ℕ) : ℝ)⁻¹) ≤ (G.cliqueNum : ℝ) := by
  have hc : Gᶜ.cliqueNum < k := by simpa only [SimpleGraph.cliqueNum_compl] using hfree
  have h := cliqueFree_real_bound Gᶜ hk hc hn
  simpa only [SimpleGraph.indepNum_compl] using h

/-- If the empty graph on α is induced-free, the independence number is less
than the order of α. -/
theorem indepNum_lt_of_empty_induced_free {α : Type*} [Fintype α]
    {n : ℕ} (G : SimpleGraph (Fin n))
    (hfree : ¬ ∃ g : α ↪ Fin n, (⊥ : SimpleGraph α) = G.comap g) :
    G.indepNum < Fintype.card α := by
  classical
  by_contra hnot
  have hcard : Fintype.card α ≤ G.indepNum := by omega
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hcardS : Fintype.card α ≤ S.card := by simpa [hS.card_eq] using hcard
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hcardS
  apply hfree
  refine ⟨g, ?_⟩
  ext x y
  change False ↔ G.Adj (g x) (g y)
  constructor
  · exact False.elim
  · intro hadj
    by_cases hxy : x = y
    · subst y
      exact G.irrefl hadj
    · exact hS.isIndepSet (hg (Set.mem_range_self x)) (hg (Set.mem_range_self y))
        (g.injective.ne hxy) hadj


/-- For a nonempty complete forbidden graph, the stronger exponent holds
from the explicit threshold `3^(2*k)`. -/
theorem nonempty_complete_graph_threshold_bound
    {α : Type*} [Fintype α] [Nonempty α] (n : ℕ) (G : SimpleGraph (Fin n))
    (hfree : ¬ ∃ g : α ↪ Fin n, SimpleGraph.completeGraph α = G.comap g)
    (hn : 3 ^ (2 * Fintype.card α) ≤ n) :
    (n : ℝ) ^ (((2 * Fintype.card α : ℕ) : ℝ)⁻¹) ≤ (G.indepNum : ℝ) := by
  have hlt := cliqueNum_lt_of_complete_induced_free G hfree
  have hk : 1 ≤ Fintype.card α := Fintype.card_pos
  exact cliqueFree_real_bound G hk hlt hn

/-- For a nonempty empty forbidden graph, the same exponent and threshold
force a clique. -/
theorem nonempty_empty_graph_threshold_bound
    {α : Type*} [Fintype α] [Nonempty α] (n : ℕ) (G : SimpleGraph (Fin n))
    (hfree : ¬ ∃ g : α ↪ Fin n, (⊥ : SimpleGraph α) = G.comap g)
    (hn : 3 ^ (2 * Fintype.card α) ≤ n) :
    (n : ℝ) ^ (((2 * Fintype.card α : ℕ) : ℝ)⁻¹) ≤ (G.cliqueNum : ℝ) := by
  have hlt := indepNum_lt_of_empty_induced_free G hfree
  have hk : 1 ≤ Fintype.card α := Fintype.card_pos
  exact indepFree_real_bound G hk hlt hn

/-- For a nonempty complete forbidden graph of order k, the exact formal
predicate holds with exponent 1/(2k), from order 3^(2k). -/
theorem nonempty_complete_graph_formal_lower_bound
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    Erdos61.IsErdosHajnalLowerBound (SimpleGraph.completeGraph α)
      (fun n : ℕ => (n : ℝ) ^ (((2 * Fintype.card α : ℕ) : ℝ)⁻¹)) := by
  unfold Erdos61.IsErdosHajnalLowerBound
  filter_upwards [Filter.eventually_ge_atTop (3 ^ (2 * Fintype.card α))] with n hn
  intro G hfree
  exact Or.inl (nonempty_complete_graph_threshold_bound n G hfree hn)

/-- For a nonempty empty forbidden graph of order k, the complementary exact
formal predicate holds with exponent 1/(2k), from order 3^(2k). -/
theorem nonempty_empty_graph_formal_lower_bound
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    Erdos61.IsErdosHajnalLowerBound (⊥ : SimpleGraph α)
      (fun n : ℕ => (n : ℝ) ^ (((2 * Fintype.card α : ℕ) : ℝ)⁻¹)) := by
  unfold Erdos61.IsErdosHajnalLowerBound
  filter_upwards [Filter.eventually_ge_atTop (3 ^ (2 * Fintype.card α))] with n hn
  intro G hfree
  exact Or.inr (nonempty_empty_graph_threshold_bound n G hfree hn)

/-- Explicit threshold for the complete forbidden graph, including order zero. -/
theorem complete_graph_threshold_bound
    {α : Type*} [Fintype α] (n : ℕ) (G : SimpleGraph (Fin n))
    (hfree : ¬ ∃ g : α ↪ Fin n, SimpleGraph.completeGraph α = G.comap g)
    (hn : 3 ^ (2 * (Fintype.card α + 1)) ≤ n) :
    (n : ℝ) ^ (((2 * (Fintype.card α + 1) : ℕ) : ℝ)⁻¹) ≤ (G.indepNum : ℝ) := by
  have hlt := cliqueNum_lt_of_complete_induced_free G hfree
  have hlt' : G.cliqueNum < Fintype.card α + 1 := by omega
  exact cliqueFree_real_bound G (by omega) hlt' hn

/-- Explicit threshold for the empty forbidden graph, including order zero. -/
theorem empty_graph_threshold_bound
    {α : Type*} [Fintype α] (n : ℕ) (G : SimpleGraph (Fin n))
    (hfree : ¬ ∃ g : α ↪ Fin n, (⊥ : SimpleGraph α) = G.comap g)
    (hn : 3 ^ (2 * (Fintype.card α + 1)) ≤ n) :
    (n : ℝ) ^ (((2 * (Fintype.card α + 1) : ℕ) : ℝ)⁻¹) ≤ (G.cliqueNum : ℝ) := by
  have hlt := indepNum_lt_of_empty_induced_free G hfree
  have hlt' : G.indepNum < Fintype.card α + 1 := by omega
  exact indepFree_real_bound G (by omega) hlt' hn

/-- The exact formal lower bound for a complete forbidden graph, including the
empty vertex type. -/
theorem complete_graph_formal_lower_bound
    {α : Type*} [Fintype α] [DecidableEq α] :
    Erdos61.IsErdosHajnalLowerBound (SimpleGraph.completeGraph α)
      (fun n : ℕ => (n : ℝ) ^ (((2 * (Fintype.card α + 1) : ℕ) : ℝ)⁻¹)) := by
  unfold Erdos61.IsErdosHajnalLowerBound
  filter_upwards [Filter.eventually_ge_atTop (3 ^ (2 * (Fintype.card α + 1)))] with n hn
  intro G hfree
  exact Or.inl (complete_graph_threshold_bound n G hfree hn)

/-- The complementary exact formal lower bound for an empty forbidden graph. -/
theorem empty_graph_formal_lower_bound
    {α : Type*} [Fintype α] [DecidableEq α] :
    Erdos61.IsErdosHajnalLowerBound (⊥ : SimpleGraph α)
      (fun n : ℕ => (n : ℝ) ^ (((2 * (Fintype.card α + 1) : ℕ) : ℝ)⁻¹)) := by
  unfold Erdos61.IsErdosHajnalLowerBound
  filter_upwards [Filter.eventually_ge_atTop (3 ^ (2 * (Fintype.card α + 1)))] with n hn
  intro G hfree
  exact Or.inr (empty_graph_threshold_bound n G hfree hn)

/-- A complete forbidden graph satisfies the exact existential conclusion. -/
theorem complete_graph_satisfies_erdos_hajnal
    {α : Type*} [Fintype α] [DecidableEq α] :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (SimpleGraph.completeGraph α)
      (fun n : ℕ => (n : ℝ) ^ c) :=
  ⟨(((2 * (Fintype.card α + 1) : ℕ) : ℝ)⁻¹), by positivity,
    complete_graph_formal_lower_bound⟩

/-- An empty forbidden graph satisfies the exact existential conclusion. -/
theorem empty_graph_satisfies_erdos_hajnal
    {α : Type*} [Fintype α] [DecidableEq α] :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (⊥ : SimpleGraph α)
      (fun n : ℕ => (n : ℝ) ^ c) :=
  ⟨(((2 * (Fintype.card α + 1) : ℕ) : ℝ)⁻¹), by positivity,
    empty_graph_formal_lower_bound⟩

/-- The exact existential conclusion holds for both complete and empty graphs. -/
theorem complete_and_empty_satisfy_erdos_hajnal
    {α : Type*} [Fintype α] [DecidableEq α] :
    (∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (SimpleGraph.completeGraph α)
      (fun n : ℕ => (n : ℝ) ^ c)) ∧
    (∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (⊥ : SimpleGraph α)
      (fun n : ℕ => (n : ℝ) ^ c)) :=
  ⟨complete_graph_satisfies_erdos_hajnal, empty_graph_satisfies_erdos_hajnal⟩

/-- A graph which is complete or empty has the uniform explicit exponent. -/
theorem complete_or_empty_formal_lower_bound
    {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    (h : H = SimpleGraph.completeGraph α ∨ H = ⊥) :
    Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ (((2 * (Fintype.card α + 1) : ℕ) : ℝ)⁻¹)) := by
  rcases h with rfl | rfl
  · exact complete_graph_formal_lower_bound
  · exact empty_graph_formal_lower_bound

/-- Exact existential conclusion, uniformly for complete or empty graphs. -/
theorem complete_or_empty_satisfies_erdos_hajnal
    {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    (h : H = SimpleGraph.completeGraph α ∨ H = ⊥) :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ c) := by
  refine ⟨(((2 * (Fintype.card α + 1) : ℕ) : ℝ)⁻¹), ?_,
    complete_or_empty_formal_lower_bound H h⟩
  positivity

/- ## Local clique and independence numbers for the P4 argument -/

noncomputable def alphaOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.induce (S : Set V)).indepNum

noncomputable def omegaOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.induce (S : Set V)).cliqueNum

/-- A maximum independent set of an induced finite subgraph, lifted into the ambient type. -/
theorem exists_indep_on {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ T : Finset V, T ⊆ S ∧ G.IsIndepSet (T : Set V) ∧ T.card = alphaOn G S := by
  classical
  obtain ⟨t, ht⟩ := (G.induce (S : Set V)).exists_isNIndepSet_indepNum
  let T : Finset V := t.map (Function.Embedding.subtype (fun x => x ∈ (S : Set V)))
  have ht' : G.IsNIndepSet (alphaOn G S) T := by
    apply (SimpleGraph.isNIndepSet_induce G).mp
    rw [← G.induce_eq_coe_induce_top]
    exact ht
  refine ⟨T, ?_, ht'.isIndepSet, ht'.card_eq⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact y.property

/-- A maximum clique of an induced finite subgraph, lifted into the ambient type. -/
theorem exists_clique_on {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ T : Finset V, T ⊆ S ∧ G.IsClique (T : Set V) ∧ T.card = omegaOn G S := by
  classical
  obtain ⟨t, ht⟩ := (G.induce (S : Set V)).exists_isNClique_cliqueNum
  let T : Finset V := t.map (Function.Embedding.subtype (fun x => x ∈ (S : Set V)))
  have ht' : G.IsNClique (omegaOn G S) T :=
    (SimpleGraph.isNClique_induce_iff (S : Set V) t _).mp ht
  refine ⟨T, ?_, ht'.isClique, ht'.card_eq⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact y.property


/-- An ambient independent set contained in `S` bounds the local independence number. -/
theorem card_le_alphaOn {V : Type*} [Fintype V] (G : SimpleGraph V) (S T : Finset V)
    (hsub : T ⊆ S) (hT : G.IsIndepSet (T : Set V)) : T.card ≤ alphaOn G S := by
  classical
  let T' := T.subtype (fun x => x ∈ (S : Set V))
  have hm : T'.map (Function.Embedding.subtype (fun x => x ∈ (S : Set V))) = T := by
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem (fun x hx => hsub hx)
  have hT' : (G.induce (S : Set V)).IsNIndepSet T.card T' := by
    have hmap : G.IsNIndepSet T.card
        (T'.map (Function.Embedding.subtype (fun x => x ∈ (S : Set V)))) := by
      rw [hm]
      exact ⟨hT, rfl⟩
    have h := (SimpleGraph.isNIndepSet_induce G).mpr hmap
    rw [G.induce_eq_coe_induce_top]
    exact h
  have hl := hT'.isIndepSet.card_le_indepNum
  rw [hT'.card_eq] at hl
  exact hl

/-- An ambient clique contained in `S` bounds the local clique number. -/
theorem card_le_omegaOn {V : Type*} [Fintype V] (G : SimpleGraph V) (S T : Finset V)
    (hsub : T ⊆ S) (hT : G.IsClique (T : Set V)) : T.card ≤ omegaOn G S := by
  classical
  let T' := T.subtype (fun x => x ∈ (S : Set V))
  have hm : T'.map (Function.Embedding.subtype (fun x => x ∈ (S : Set V))) = T := by
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem (fun x hx => hsub hx)
  have hT' : (G.induce (S : Set V)).IsNClique T.card T' := by
    rw [SimpleGraph.isNClique_induce_iff, hm]
    exact ⟨hT, rfl⟩
  have hl := hT'.isClique.card_le_cliqueNum
  rw [hT'.card_eq] at hl
  exact hl


/-- Three consecutive edges and the three missing chords induce `P4`. -/
theorem induced_p4_of_path {V : Type*} (G : SimpleGraph V) (v0 v1 v2 v3 : V)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h02 : ¬ G.Adj v0 v2) (h03 : ¬ G.Adj v0 v3) (h13 : ¬ G.Adj v1 v3) :
    ∃ e : Fin 4 ↪ V, SimpleGraph.pathGraph 4 = G.comap e := by
  classical
  have h01ne : v0 ≠ v1 := h01.ne
  have h12ne : v1 ≠ v2 := h12.ne
  have h23ne : v2 ≠ v3 := h23.ne
  have h02ne : v0 ≠ v2 := by
    intro h
    subst v2
    exact h03 h23
  have h03ne : v0 ≠ v3 := by
    intro h
    subst v3
    exact h13 h01.symm
  have h13ne : v1 ≠ v3 := by
    intro h
    subst v3
    exact h03 h01
  have h20 : ¬ G.Adj v2 v0 := fun h => h02 h.symm
  have h30 : ¬ G.Adj v3 v0 := fun h => h03 h.symm
  have h31 : ¬ G.Adj v3 v1 := fun h => h13 h.symm
  let f : Fin 4 → V := ![v0, v1, v2, v3]
  have hf : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [f, eq_comm]
  let e : Fin 4 ↪ V := ⟨f, hf⟩
  refine ⟨e, ?_⟩
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [SimpleGraph.pathGraph_adj, e, f, h01, h01.symm, h12, h12.symm,
      h23, h23.symm, h02, h20, h03, h30, h13, h31]

/-- A stable set meeting every clique vertex, and a clique missing a neighbor
of every stable vertex, force an induced four-vertex path.  In particular,
disjoint maximal stable sets and maximal cliques have this property. -/
theorem induced_p4_of_dominating_pair {V : Type*} (G : SimpleGraph V)
    (I C : Finset V) (hI : I.Nonempty)
    (hind : G.IsIndepSet (I : Set V)) (hclique : G.IsClique (C : Set V))
    (hidom : ∀ d ∈ C, ∃ j ∈ I, G.Adj j d)
    (hcmiss : ∀ i ∈ I, ∃ d ∈ C, ¬ G.Adj i d) :
    ∃ e : Fin 4 ↪ V, SimpleGraph.pathGraph 4 = G.comap e := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image I
    (fun x => (C.filter (G.Adj x)).card) hI
  obtain ⟨d, hd, hid⟩ := hcmiss i hi
  obtain ⟨j, hj, hjd⟩ := hidom d hd
  have hdiff : ∃ c ∈ C, G.Adj i c ∧ ¬ G.Adj j c := by
    by_contra hn
    push Not at hn
    have hsub : C.filter (G.Adj i) ⊆ C.filter (G.Adj j) := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx'.1, hn x hx'.1 hx'.2⟩
    have hne : C.filter (G.Adj i) ≠ C.filter (G.Adj j) := by
      intro heq
      have hdj : d ∈ C.filter (G.Adj j) := Finset.mem_filter.mpr ⟨hd, hjd⟩
      have hdi : d ∈ C.filter (G.Adj i) := by simpa only [heq] using hdj
      exact hid (Finset.mem_filter.mp hdi).2
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hle := hmax j hj
    omega
  obtain ⟨c, hc, hic, hjc⟩ := hdiff
  have hcdne : c ≠ d := by
    intro h
    subst d
    exact hid hic
  have hijne : i ≠ j := by
    intro h
    subst j
    exact hid hjd
  have hcd : G.Adj c d := hclique hc hd hcdne
  have hij : ¬ G.Adj i j := hind hi hj hijne
  have hcj : ¬ G.Adj c j := fun h => hjc h.symm
  exact induced_p4_of_path G i c d j hic hcd hjd.symm hid hij hcj

/-- In a `P4`-free induced vertex set, a nonempty maximum stable set meets
any maximum clique.  Maximality is derived from the exact cardinal maxima. -/
theorem max_indep_intersects_max_clique {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S I C : Finset V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, SimpleGraph.pathGraph 4 = G.comap e)
    (hIne : I.Nonempty) (hIsub : I ⊆ S) (hind : G.IsIndepSet (I : Set V))
    (hIcard : I.card = alphaOn G S)
    (hCsub : C ⊆ S) (hclique : G.IsClique (C : Set V))
    (hCcard : C.card = omegaOn G S) : ¬ Disjoint I C := by
  classical
  intro hdis
  have hidom : ∀ d ∈ C, ∃ j ∈ I, G.Adj j d := by
    intro d hd
    have hdnot : d ∉ I := by
      intro hdi
      exact (Finset.disjoint_left.mp hdis) hdi hd
    by_contra hn
    push Not at hn
    have hind' : G.IsIndepSet ((insert d I : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact G.irrefl hadj
        · exact hn y hy hadj.symm
      · rcases hy with rfl | hy
        · exact hn x hx hadj
        · exact hind hx hy hxy hadj
    have hs : insert d I ⊆ S := Finset.insert_subset (hCsub hd) hIsub
    have hc := card_le_alphaOn G S (insert d I) hs hind'
    rw [Finset.card_insert_of_notMem hdnot, hIcard] at hc
    omega
  have hcmiss : ∀ i ∈ I, ∃ d ∈ C, ¬ G.Adj i d := by
    intro i hi
    have hinot : i ∉ C := by
      intro hic
      exact (Finset.disjoint_left.mp hdis) hi hic
    by_contra hn
    push Not at hn
    have hclique' : G.IsClique ((insert i C : Finset V) : Set V) := by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem (by simpa using hinot)]
      exact ⟨hclique, fun d hd => hn d hd⟩
    have hs : insert i C ⊆ S := Finset.insert_subset (hIsub hi) hCsub
    have hc := card_le_omegaOn G S (insert i C) hs hclique'
    rw [Finset.card_insert_of_notMem hinot, hCcard] at hc
    omega
  exact hfree (induced_p4_of_dominating_pair G I C hIne hind hclique hidom hcmiss)

/-- Independence number is monotone under restricting the vertex set. -/
theorem alphaOn_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) (hTS : T ⊆ S) : alphaOn G T ≤ alphaOn G S := by
  obtain ⟨A, hAsub, hAind, hAcard⟩ := exists_indep_on G T
  rw [← hAcard]
  exact card_le_alphaOn G S A (hAsub.trans hTS) hAind

/-- Clique number is monotone under restricting the vertex set. -/
theorem omegaOn_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) (hTS : T ⊆ S) : omegaOn G T ≤ omegaOn G S := by
  obtain ⟨C, hCsub, hCclique, hCcard⟩ := exists_clique_on G T
  rw [← hCcard]
  exact card_le_omegaOn G S C (hCsub.trans hTS) hCclique

/-- A maximum independent set on a nonempty set is nonempty. -/
theorem max_indep_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S I : Finset V) (hS : S.Nonempty) (hIcard : I.card = alphaOn G S) :
    I.Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hS
  have hs : ({x} : Finset V) ⊆ S := by simpa using hx
  have hind : G.IsIndepSet (({x} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    subst a
    subst b
    exact G.irrefl hadj
  have h := card_le_alphaOn G S {x} hs hind
  simp only [Finset.card_singleton] at h
  apply Finset.card_pos.mp
  omega

/-- Deleting a maximum independent set from a nonempty P4-free graph
strictly decreases the clique number. -/
theorem p4_delete_max_indep_drops_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S I : Finset V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, SimpleGraph.pathGraph 4 = G.comap e)
    (hIne : I.Nonempty) (hIsub : I ⊆ S) (hind : G.IsIndepSet (I : Set V))
    (hIcard : I.card = alphaOn G S) :
    omegaOn G (S \ I) + 1 ≤ omegaOn G S := by
  classical
  obtain ⟨C, hCsub, hclique, hCcard⟩ := exists_clique_on G (S \ I)
  have hmono := omegaOn_mono G S (S \ I) Finset.sdiff_subset
  by_contra hn
  have heq : omegaOn G (S \ I) = omegaOn G S := by omega
  have hdis : Disjoint I C := by
    apply Finset.disjoint_left.mpr
    intro x hxi hxc
    exact (Finset.mem_sdiff.mp (hCsub hxc)).2 hxi
  have hCsubS : C ⊆ S := hCsub.trans Finset.sdiff_subset
  exact (max_indep_intersects_max_clique G S I C hfree hIne hIsub hind hIcard
    hCsubS hclique (hCcard.trans heq)) hdis

/-- Every induced subset of a P4-free graph satisfies `|S| ≤ α(S) ω(S)`. -/
theorem p4_card_on {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, SimpleGraph.pathGraph 4 = G.comap e)
    (S : Finset V) : S.card ≤ alphaOn G S * omegaOn G S := by
  classical
  have hmain : ∀ n : ℕ, ∀ T : Finset V, T.card = n →
      T.card ≤ alphaOn G T * omegaOn G T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTcard
      by_cases hT : T.Nonempty
      · obtain ⟨I, hIsub, hind, hIcard⟩ := exists_indep_on G T
        have hIne := max_indep_nonempty G T I hT hIcard
        have hsplit : (T \ I).card + I.card = T.card := by
          simpa only [Finset.union_eq_left.mpr hIsub] using Finset.card_sdiff_add_card T I
        have hsmall : (T \ I).card < n := by
          have hp := Finset.card_pos.mpr hIne
          omega
        have hr := ih (T \ I).card hsmall (T \ I) rfl
        have ha := alphaOn_mono G T (T \ I) Finset.sdiff_subset
        have hb := p4_delete_max_indep_drops_clique G T I hfree hIne hIsub hind hIcard
        calc
          T.card = I.card + (T \ I).card := by omega
          _ = alphaOn G T + (T \ I).card := by rw [hIcard]
          _ ≤ alphaOn G T + alphaOn G (T \ I) * omegaOn G (T \ I) :=
            Nat.add_le_add_left hr _
          _ ≤ alphaOn G T + alphaOn G T * omegaOn G (T \ I) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _
          _ = alphaOn G T * (omegaOn G (T \ I) + 1) := by ring
          _ ≤ alphaOn G T * omegaOn G T := Nat.mul_le_mul_left _ hb
      · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
        subst T
        simp
  exact hmain S.card S rfl

/-- The constant-one product bound for an induced-P4-free graph. -/
theorem p4_card_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, SimpleGraph.pathGraph 4 = G.comap e) :
    Fintype.card V ≤ G.indepNum * G.cliqueNum := by
  classical
  have h := p4_card_on G hfree Finset.univ
  obtain ⟨I, hIsub, hind, hIcard⟩ := exists_indep_on G Finset.univ
  obtain ⟨C, hCsub, hclique, hCcard⟩ := exists_clique_on G Finset.univ
  have hi : alphaOn G Finset.univ ≤ G.indepNum := by
    rw [← hIcard]
    exact hind.card_le_indepNum
  have hw : omegaOn G Finset.univ ≤ G.cliqueNum := by
    rw [← hCcard]
    exact hclique.card_le_cliqueNum
  simpa only [Finset.card_univ] using h.trans (Nat.mul_le_mul hi hw)



/-- Every P4-free graph has a clique or independent set of order at least `√|V|`. -/
theorem p4_homogeneous {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, SimpleGraph.pathGraph 4 = G.comap e) :
    (Fintype.card V : ℝ) ^ ((2 : ℝ)⁻¹) ≤
      max (G.indepNum : ℝ) (G.cliqueNum : ℝ) := by
  let m := max G.indepNum G.cliqueNum
  have hcard : Fintype.card V ≤ m ^ 2 := by
    calc
      Fintype.card V ≤ G.indepNum * G.cliqueNum := p4_card_bound G hfree
      _ ≤ m * m := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
      _ = m ^ 2 := (pow_two m).symm
  have hR : (Fintype.card V : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hcard
  have hroot := Real.rpow_le_rpow (Nat.cast_nonneg (Fintype.card V)) hR
    (by positivity : (0 : ℝ) ≤ (((2 : ℕ) : ℝ)⁻¹))
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega : (2 : ℕ) ≠ 0)] at hroot
  simpa [m, Nat.cast_max] using hroot

/-- The exact specification predicate for P4 holds for every order, with exponent `1/2`. -/
theorem p4_formal_lower_bound :
    Erdos61.IsErdosHajnalLowerBound (SimpleGraph.pathGraph 4)
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ)⁻¹)) := by
  unfold Erdos61.IsErdosHajnalLowerBound
  apply Filter.Eventually.of_forall
  intro n G hfree
  have h := p4_homogeneous G hfree
  simpa only [Fintype.card_fin, le_max_iff] using h

/-- P4 satisfies the exact existential conclusion of the specification. -/
theorem p4_satisfies_erdos_hajnal :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (SimpleGraph.pathGraph 4)
      (fun n : ℕ => (n : ℝ) ^ c) :=
  ⟨(2 : ℝ)⁻¹, by norm_num, p4_formal_lower_bound⟩

/-- If `H` is an induced subgraph of P4, every `H`-free graph is P4-free.
The exact lower-bound predicate therefore holds for all orders with exponent `1/2`. -/
theorem p4_induced_subgraph_formal_lower_bound
    {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    (hsub : ∃ e : α ↪ Fin 4, H = (SimpleGraph.pathGraph 4).comap e) :
    Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ)⁻¹)) := by
  unfold Erdos61.IsErdosHajnalLowerBound
  apply Filter.Eventually.of_forall
  intro n G hfree
  have hp4 : ¬ ∃ e : Fin 4 ↪ Fin n, SimpleGraph.pathGraph 4 = G.comap e := by
    rintro ⟨e, he⟩
    obtain ⟨e', he'⟩ := hsub
    apply hfree
    refine ⟨e'.trans e, ?_⟩
    calc
      H = (SimpleGraph.pathGraph 4).comap e' := he'
      _ = (G.comap e).comap e' := by rw [he]
      _ = G.comap (e'.trans e) := rfl
  have h := p4_homogeneous G hp4
  simpa only [Fintype.card_fin, le_max_iff] using h

/-- The exact existential conclusion for every induced subgraph of P4. -/
theorem p4_induced_subgraph_satisfies_erdos_hajnal
    {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    (hsub : ∃ e : α ↪ Fin 4, H = (SimpleGraph.pathGraph 4).comap e) :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ c) :=
  ⟨(2 : ℝ)⁻¹, by norm_num, p4_induced_subgraph_formal_lower_bound H hsub⟩

end Erdos61Partial

/- Kernel dependency audit of every declaration in this file. -/
#print axioms Erdos61Partial.edgeColorDirect
#print axioms Erdos61Partial.edgeColorDirect_pair
#print axioms Erdos61Partial.ramsey_indep_or_clique
#print axioms Erdos61Partial.cliqueFree_card_bound
#print axioms Erdos61Partial.cliqueFree_real_bound
#print axioms Erdos61Partial.cliqueNum_lt_of_complete_induced_free
#print axioms Erdos61Partial.indepFree_real_bound
#print axioms Erdos61Partial.indepNum_lt_of_empty_induced_free
#print axioms Erdos61Partial.nonempty_complete_graph_threshold_bound
#print axioms Erdos61Partial.nonempty_empty_graph_threshold_bound
#print axioms Erdos61Partial.nonempty_complete_graph_formal_lower_bound
#print axioms Erdos61Partial.nonempty_empty_graph_formal_lower_bound
#print axioms Erdos61Partial.complete_graph_threshold_bound
#print axioms Erdos61Partial.empty_graph_threshold_bound
#print axioms Erdos61Partial.complete_graph_formal_lower_bound
#print axioms Erdos61Partial.empty_graph_formal_lower_bound
#print axioms Erdos61Partial.complete_graph_satisfies_erdos_hajnal
#print axioms Erdos61Partial.empty_graph_satisfies_erdos_hajnal
#print axioms Erdos61Partial.complete_and_empty_satisfy_erdos_hajnal
#print axioms Erdos61Partial.complete_or_empty_formal_lower_bound
#print axioms Erdos61Partial.complete_or_empty_satisfies_erdos_hajnal
#print axioms Erdos61Partial.alphaOn
#print axioms Erdos61Partial.omegaOn
#print axioms Erdos61Partial.exists_indep_on
#print axioms Erdos61Partial.exists_clique_on
#print axioms Erdos61Partial.card_le_alphaOn
#print axioms Erdos61Partial.card_le_omegaOn
#print axioms Erdos61Partial.induced_p4_of_path
#print axioms Erdos61Partial.induced_p4_of_dominating_pair
#print axioms Erdos61Partial.max_indep_intersects_max_clique
#print axioms Erdos61Partial.alphaOn_mono
#print axioms Erdos61Partial.omegaOn_mono
#print axioms Erdos61Partial.max_indep_nonempty
#print axioms Erdos61Partial.p4_delete_max_indep_drops_clique
#print axioms Erdos61Partial.p4_card_on
#print axioms Erdos61Partial.p4_card_bound
#print axioms Erdos61Partial.p4_homogeneous
#print axioms Erdos61Partial.p4_formal_lower_bound
#print axioms Erdos61Partial.p4_satisfies_erdos_hajnal
#print axioms Erdos61Partial.p4_induced_subgraph_formal_lower_bound
#print axioms Erdos61Partial.p4_induced_subgraph_satisfies_erdos_hajnal
