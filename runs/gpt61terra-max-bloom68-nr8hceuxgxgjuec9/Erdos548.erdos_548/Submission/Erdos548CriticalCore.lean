import Mathlib

/-!
A general finite-set reduction underlying attempts at Erdős--Sós.  If a
finite (hyper)graph has more than r/2 edges per vertex, some induced subgraph
still exceeds the threshold and, for *every* nonempty vertex set A in it,
the number of incident edges is > r|A|/2.  For ordinary graphs take r=k-1.
No form of the tree-embedding conjecture is assumed.
-/

open SimpleGraph

namespace Erdos548CriticalCore

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Edges whose (nonempty) vertex sets are fully contained in W. -/
def induced (edges : Finset E) (vertices : E → Finset V) (W : Finset V) : Finset E :=
  edges.filter fun e => vertices e ⊆ W

/-- Edges of W removed by deleting A.  For a graph these are exactly edges
    with at least one endpoint in A, including edges internal to A only once. -/
def incident (edges : Finset E) (vertices : E → Finset V) (W A : Finset V) : Finset E :=
  induced edges vertices W \ induced edges vertices (W \ A)

lemma induced_mono (edges : Finset E) (vertices : E → Finset V) {W W' : Finset V}
    (h : W ⊆ W') : induced edges vertices W ⊆ induced edges vertices W' := by
  intro e he
  obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨he, hv.trans h⟩

/-- Choose a minimum-cardinality induced subgraph of positive surplus.  It has
    strict incident-edge expansion on every nonempty subset. -/
theorem exists_critical_core (edges : Finset E) (vertices : E → Finset V)
    (hnonempty : ∀ e ∈ edges, (vertices e).Nonempty) (U : Finset V) (r : ℕ)
    (h : r * U.card < 2 * (induced edges vertices U).card) :
    ∃ W : Finset V, W ⊆ U ∧ W.Nonempty ∧
      r * W.card < 2 * (induced edges vertices W).card ∧
      ∀ A : Finset V, A ⊆ W → A.Nonempty →
        r * A.card < 2 * (incident edges vertices W A).card := by
  classical
  let candidates : Finset (Finset V) := U.powerset.filter
    (fun W => r * W.card < 2 * (induced edges vertices W).card)
  have hnonemptyCandidates : candidates.Nonempty := by
    refine ⟨U, ?_⟩
    simp [candidates, h]
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image candidates Finset.card hnonemptyCandidates
  have hWsubset : W ⊆ U := (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1)
  have hWpos : r * W.card < 2 * (induced edges vertices W).card := (Finset.mem_filter.mp hW).2
  have hWne : W.Nonempty := by
    by_contra hn
    have hWempty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hEempty : induced edges vertices (∅ : Finset V) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heE, heSub⟩ := Finset.mem_filter.mp he
      obtain ⟨v, hv⟩ := hnonempty e heE
      have : v ∈ (∅ : Finset V) := heSub hv
      simp at this
    rw [hWempty, hEempty] at hWpos
    simp at hWpos
  refine ⟨W, hWsubset, hWne, hWpos, ?_⟩
  intro A hA hAne
  have hCard : (W \ A).card + A.card = W.card := Finset.card_sdiff_add_card_eq_card hA
  have hApos : 0 < A.card := Finset.card_pos.mpr hAne
  have hsmall : (W \ A).card < W.card := by omega
  have hNotPositive : 2 * (induced edges vertices (W \ A)).card ≤ r * (W \ A).card := by
    by_contra hn
    have hbad : r * (W \ A).card < 2 * (induced edges vertices (W \ A)).card := by omega
    have hcand : W \ A ∈ candidates := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hWsubset), hbad⟩
    have hle := hmin (W \ A) hcand
    omega
  have hedgeSubset : induced edges vertices (W \ A) ⊆ induced edges vertices W :=
    induced_mono edges vertices Finset.sdiff_subset
  have hedgeSum : (incident edges vertices W A).card +
      (induced edges vertices (W \ A)).card = (induced edges vertices W).card := by
    exact Finset.card_sdiff_add_card_eq_card hedgeSubset
  have hmul : r * (W \ A).card + r * A.card = r * W.card := by
    rw [← Nat.mul_add, hCard]
  omega

/-- Specialization to ordinary simple graphs, with a finite edge set and
    ordinary unordered edges.  This is a structural reduction, not a tree
    embedding proof. -/
theorem graph_has_critical_core [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (h : r * Fintype.card V < 2 * G.edgeFinset.card) :
    ∃ W : Finset V, W.Nonempty ∧
      r * W.card < 2 * (induced G.edgeFinset Sym2.toFinset W).card ∧
      ∀ A : Finset V, A ⊆ W → A.Nonempty →
        r * A.card < 2 * (incident G.edgeFinset Sym2.toFinset W A).card := by
  classical
  have hE : ∀ e ∈ G.edgeFinset, (Sym2.toFinset e).Nonempty := by
    intro e he
    exact Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
  have hdense : r * (Finset.univ : Finset V).card <
      2 * (induced G.edgeFinset Sym2.toFinset Finset.univ).card := by
    simpa [induced] using h
  obtain ⟨W, _, hwne, hW, hall⟩ :=
    exists_critical_core G.edgeFinset Sym2.toFinset hE Finset.univ r hdense
  exact ⟨W, hwne, hW, hall⟩



/-- Singleton incident edges are in bijection with neighbors in the induced
    subgraph; this uses unordered edges and does not double-count them. -/
theorem incident_singleton_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Finset V) (v : V) (hv : v ∈ W) :
    (incident G.edgeFinset Sym2.toFinset W {v}).card =
      (W.filter (G.Adj v)).card := by
  classical
  have himage : incident G.edgeFinset Sym2.toFinset W {v} =
      (W.filter (G.Adj v)).image (fun u => s(v, u)) := by
    ext e
    constructor
    · intro he
      obtain ⟨heW, heNot⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heG, heSub⟩ := Finset.mem_filter.mp heW
      have hvEdge : v ∈ e.toFinset := by
        by_contra hvNot
        apply heNot
        apply Finset.mem_filter.mpr
        refine ⟨heG, ?_⟩
        intro z hz
        have hzv : z ≠ v := by
          intro h
          subst z
          exact hvNot hz
        exact Finset.mem_sdiff.mpr ⟨heSub hz, by simpa using hzv⟩
      have hvSym : v ∈ e := Sym2.mem_toFinset.mp hvEdge
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := by simpa using heG
        rcases Sym2.mem_iff.mp hvSym with h | h
        · subst a
          have hbW : b ∈ W := heSub (by simp [Sym2.mem_toFinset, Sym2.mem_iff])
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbW, hab⟩, rfl⟩
        · subst b
          have haW : a ∈ W := heSub (by simp [Sym2.mem_toFinset, Sym2.mem_iff])
          exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haW, hab.symm⟩, Sym2.eq_swap⟩
    · intro he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨huW, hadj⟩ := Finset.mem_filter.mp hu
      have heG : s(v, u) ∈ G.edgeFinset := by simpa using hadj
      apply Finset.mem_sdiff.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨heG, ?_⟩
        intro z hz
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> assumption
      · intro hnot
        have hSub := (Finset.mem_filter.mp hnot).2
        have hm : v ∈ (s(v, u) : Sym2 V).toFinset := by
          simp [Sym2.mem_toFinset, Sym2.mem_iff]
        have : v ∈ W \ {v} := hSub hm
        simp at this
  rw [himage]
  have hinj : Function.Injective (fun u : V => s(v, u)) := by
    intro a b h
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁
  exact Finset.card_image_of_injective _ hinj

/-- The critical incidence property gives the familiar half-k minimum degree
    inside the core, for every k >= 1. -/
theorem critical_implies_min_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Finset V) (k : ℕ) (hk : 1 ≤ k)
    (hinc : ∀ A : Finset V, A ⊆ W → A.Nonempty →
      (k - 1) * A.card < 2 * (incident G.edgeFinset Sym2.toFinset W A).card)
    (v : V) (hv : v ∈ W) :
    (k + 1) / 2 ≤ (W.filter (G.Adj v)).card := by
  have hone := hinc {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  rw [incident_singleton_card G W v hv] at hone
  simp only [Finset.card_singleton, mul_one] at hone
  omega

/-- A dense simple graph automatically has at least r+2 vertices. -/
theorem dense_graph_order_large [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (h : r * Fintype.card V < 2 * G.edgeFinset.card) :
    r + 2 ≤ Fintype.card V := by
  classical
  let n := Fintype.card V
  have he : G.edgeFinset.card ≤ n.choose 2 := card_edgeFinset_le_card_choose_two
  have hcomb : 2 * n.choose 2 ≤ n * (n - 1) := by
    rw [Nat.choose_two_right]
    omega
  have hlt : r * n < n * (n - 1) := by
    change r * n < 2 * G.edgeFinset.card at h
    omega
  by_contra hn
  have hsub : n - 1 ≤ r := by omega
  have hmul : n * (n - 1) ≤ n * r := Nat.mul_le_mul_left n hsub
  have hcomm : n * r = r * n := Nat.mul_comm n r
  omega

/-- Restriction to the critical core cannot create a forbidden target copy.
    We also establish that the new host still has at least r+2 vertices. -/
theorem critical_counterexample_core [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X : Type*} (T : SimpleGraph X)
    (r : ℕ) (h : r * Fintype.card V < 2 * G.edgeFinset.card)
    (hfree : ¬ T.IsContained G) :
    ∃ W : Finset V, W.Nonempty ∧ r + 2 ≤ W.card ∧
      r * W.card < 2 * (induced G.edgeFinset Sym2.toFinset W).card ∧
      (∀ A : Finset V, A ⊆ W → A.Nonempty →
        r * A.card < 2 * (incident G.edgeFinset Sym2.toFinset W A).card) ∧
      ¬ T.IsContained (G.induce (W : Set V)) := by
  classical
  obtain ⟨W, hWne, hW, hinc⟩ := graph_has_critical_core G r h
  have heq : (induced G.edgeFinset Sym2.toFinset W).card =
      (G.induce (W : Set V)).edgeFinset.card := by
    exact card_filter_edgeFinset_toFinset_subset W
  have hsubdensity : r * Fintype.card ↥(W : Set V) <
      2 * (G.induce (W : Set V)).edgeFinset.card := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
    rw [heq] at hW
    exact hW
  have hsize : r + 2 ≤ W.card := by
    have hh := dense_graph_order_large (G.induce (W : Set V)) r hsubdensity
    simpa using hh
  refine ⟨W, hWne, hsize, hW, hinc, ?_⟩
  intro hcopy
  exact hfree (hcopy.trans ⟨SimpleGraph.Copy.induce G (W : Set V)⟩)

/-- The actual +1 edge bound of the specification supplies the density
    hypothesis above, for k >= 1. -/
theorem spec_counterexample_core (n k : ℕ) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X : Type*} (T : SimpleGraph X)
    (hG : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (hfree : ¬ T.IsContained G) :
    ∃ W : Finset (Fin n), W.Nonempty ∧ k + 1 ≤ W.card ∧
      (k - 1) * W.card < 2 * (induced G.edgeFinset Sym2.toFinset W).card ∧
      (∀ A : Finset (Fin n), A ⊆ W → A.Nonempty →
        (k - 1) * A.card < 2 * (incident G.edgeFinset Sym2.toFinset W A).card) ∧
      ¬ T.IsContained (G.induce (W : Set (Fin n))) := by
  classical
  have hsub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hq : ((k - 1 : ℕ) : ℚ) * n < 2 * (G.edgeSet.ncard : ℚ) := by
    rw [hsub]
    linarith
  have hnat : (k - 1) * n < 2 * G.edgeSet.ncard := by exact_mod_cast hq
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hdense : (k - 1) * Fintype.card (Fin n) < 2 * G.edgeFinset.card := by
    simpa [hcard] using hnat
  obtain ⟨W, hne, hsize, hd, hi, hf⟩ :=
    critical_counterexample_core G T (k - 1) hdense hfree
  refine ⟨W, hne, ?_, hd, hi, hf⟩
  omega

#print axioms exists_critical_core
#print axioms graph_has_critical_core
#print axioms incident_singleton_card
#print axioms critical_implies_min_degree
#print axioms dense_graph_order_large
#print axioms critical_counterexample_core
#print axioms spec_counterexample_core

end Erdos548CriticalCore
