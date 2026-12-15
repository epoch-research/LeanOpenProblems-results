import Submission.RandomBernoulli

/-!
# Probabilistic deletion in finite graphs

A Bernoulli sample is described by one Boolean per unordered pair of vertices;
diagonal pairs are ignored.  We average the deletion bound over all samples.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace Erdos714Random

section Graphs

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The graph with precisely the selected non-diagonal unordered pairs as edges. -/
noncomputable def sampleGraph (ω : Sym2 V → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ω e = true}

open scoped Classical in
lemma sample_edgeFinset (ω : Sym2 V → Bool) :
    (sampleGraph ω).edgeFinset = (⊤ : SimpleGraph V).edgeFinset.filter (fun e => ω e = true) := by
  classical
  ext e
  have hm : e ∈ (sampleGraph ω).edgeFinset ↔ e ∈ (sampleGraph ω).edgeSet := mem_edgeFinset
  rw [hm, mem_filter, mem_edgeFinset, edgeSet_top]
  change (e ∈ (SimpleGraph.fromEdgeSet {e | ω e = true}).edgeSet ↔ _)
  rw [edgeSet_fromEdgeSet]
  simp [and_comm]

open scoped Classical in
/-- The edge count is a sum of the individual edge indicators. -/
lemma sample_edge_count (ω : Sym2 V → Bool) :
    ((sampleGraph ω).edgeFinset.card : ℝ) =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, if ω e then (1 : ℝ) else 0 := by
  classical
  rw [sample_edgeFinset, Finset.sum_boole]

open scoped Classical in
/-- A labelled embedding is present precisely when all its edges are selected. -/
lemma allOn_map_edges (H : SimpleGraph W) (f : W ↪ V) (ω : Sym2 V → Bool) :
    allOn (H.map f).edgeFinset ω = if H.map f ≤ sampleGraph ω then 1 else 0 := by
  classical
  rw [allOn_eq]
  congr 1
  rw [← edgeFinset_subset_edgeFinset, sample_edgeFinset]
  apply propext
  constructor
  · intro h e he
    exact Finset.mem_filter.mpr ⟨edgeFinset_mono (show H.map f ≤ ⊤ from le_top) he, h e he⟩
  · intro h e he
    exact (Finset.mem_filter.mp (h he)).2

open scoped Classical in
/-- Labelled copies inject into vertex embeddings whose edge sets are selected. -/
lemma labelledCopyCount_le_allOn (H : SimpleGraph W) (ω : Sym2 V → Bool) :
    ((sampleGraph ω).labelledCopyCount H : ℝ) ≤
      ∑ f : W ↪ V, allOn (H.map f).edgeFinset ω := by
  classical
  let T : Finset (W ↪ V) := univ.filter (fun f => H.map f ≤ sampleGraph ω)
  let ϕ : H.Copy (sampleGraph ω) → {f // f ∈ T} := fun c =>
    ⟨c.toEmbedding, by
      simp only [T, mem_filter, mem_univ, true_and]
      exact (map_le_iff_le_comap _ _ _).2 c.toHom.le_comap⟩
  have hϕ : Function.Injective ϕ := by
    intro a b hab
    apply Copy.ext
    intro x
    have heq : a.toEmbedding = b.toEmbedding := congrArg Subtype.val hab
    exact DFunLike.congr_fun heq x
  have hcard : (sampleGraph ω).labelledCopyCount H ≤ T.card := by
    have hc := Fintype.card_le_of_injective ϕ hϕ
    simpa [labelledCopyCount] using hc
  have hsum : (T.card : ℝ) = ∑ f : W ↪ V, allOn (H.map f).edgeFinset ω := by
    simp_rw [allOn_map_edges]
    rw [Finset.sum_boole]
  exact (by exact_mod_cast hcard : ((sampleGraph ω).labelledCopyCount H : ℝ) ≤ T.card).trans hsum.le

open scoped Classical in
/-- The expectation of the edge count. -/
lemma expected_edges (p : ℝ) :
    (∑ ω : Sym2 V → Bool,
      bernoulliWeight p ω * ((sampleGraph ω).edgeFinset.card : ℝ)) =
        ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) * p := by
  classical
  have hsingle (e : Sym2 V) :
      (∑ ω : Sym2 V → Bool, bernoulliWeight p ω * (if ω e then (1 : ℝ) else 0)) = p := by
    simpa [allOn] using sum_bernoulliWeight_mul_allOn p ({e} : Finset (Sym2 V))
  calc
    _ = ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        ∑ ω : Sym2 V → Bool, bernoulliWeight p ω * (if ω e then (1 : ℝ) else 0) := by
          simp_rw [sample_edge_count, Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) * p := by simp only [hsingle, Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
/-- The sum of expectations over all injective labelled vertex maps. -/
lemma expected_labelled_patterns (p : ℝ) (H : SimpleGraph W) :
    (∑ ω : Sym2 V → Bool, bernoulliWeight p ω *
      (∑ f : W ↪ V, allOn (H.map f).edgeFinset ω)) =
        (Fintype.card (W ↪ V) : ℝ) * p ^ H.edgeFinset.card := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [sum_bernoulliWeight_mul_allOn]

open scoped Classical in
/-- General finite probabilistic deletion bound for any forbidden graph with an edge.
    There is no assumption about induced copies. -/
theorem probabilistic_deletion (H : SimpleGraph W) (hH : H ≠ ⊥)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) * p ≤
      (extremalNumber (Fintype.card V) H : ℝ) +
        (Fintype.card (W ↪ V) : ℝ) * p ^ H.edgeFinset.card := by
  classical
  have hpoint (ω : Sym2 V → Bool) :
      ((sampleGraph ω).edgeFinset.card : ℝ) ≤
        (extremalNumber (Fintype.card V) H : ℝ) +
          ∑ f : W ↪ V, allOn (H.map f).edgeFinset ω := by
    let G := sampleGraph ω
    have hkill : G.edgeFinset.card ≤
        extremalNumber (Fintype.card V) H + G.labelledCopyCount H := by
      have h1 := le_card_edgeFinset_killCopies_add_copyCount (G := G) (H := H)
      have h2 : (G.killCopies H).edgeFinset.card ≤ extremalNumber (Fintype.card V) H := by
        convert! card_edgeFinset_le_extremalNumber (free_killCopies (G := G) hH)
      have h3 := copyCount_le_labelledCopyCount (G := G) (H := H)
      omega
    have hkill' : (G.edgeFinset.card : ℝ) ≤
        (extremalNumber (Fintype.card V) H : ℝ) + (G.labelledCopyCount H : ℝ) := by
      exact_mod_cast hkill
    exact hkill'.trans (add_le_add (le_refl _) (labelledCopyCount_le_allOn H ω))
  have hsum : (∑ ω : Sym2 V → Bool, bernoulliWeight p ω *
      ((sampleGraph ω).edgeFinset.card : ℝ)) ≤
    ∑ ω : Sym2 V → Bool, bernoulliWeight p ω *
      ((extremalNumber (Fintype.card V) H : ℝ) +
        ∑ f : W ↪ V, allOn (H.map f).edgeFinset ω) := by
    apply Finset.sum_le_sum
    intro ω hω
    exact mul_le_mul_of_nonneg_left (hpoint ω) (bernoulliWeight_nonneg p hp hp' ω)
  rw [expected_edges] at hsum
  have hright : (∑ ω : Sym2 V → Bool, bernoulliWeight p ω *
      ((extremalNumber (Fintype.card V) H : ℝ) +
        ∑ f : W ↪ V, allOn (H.map f).edgeFinset ω)) =
      (extremalNumber (Fintype.card V) H : ℝ) +
        (Fintype.card (W ↪ V) : ℝ) * p ^ H.edgeFinset.card := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_bernoulliWeight, one_mul, expected_labelled_patterns]
  rwa [hright] at hsum

end Graphs

end Erdos714Random
