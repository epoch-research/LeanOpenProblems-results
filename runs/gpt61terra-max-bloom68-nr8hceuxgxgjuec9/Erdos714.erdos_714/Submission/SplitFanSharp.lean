import Submission.SplitFanReal
import Submission.KSTCounting
import Submission.Triple

/-!
# Split fans: sharpness from the existing quadratic norm graph

The previous files prove the upper bound.  Here the already formalized `K₃,₃`
norm-graph lower bound is transferred to the present bipartite formulation.
We take the bipartite double of an extremal `K₃,₃`-free graph: its two shores
are independent copies of `Fin n`, with cross-incidence `G.Adj`.  Each edge of
`G` appears in both orientations, and no selected complete bipartite graph can
identify a row with a column (that would create a loop).

Thus, for every `n ≥ 16`, there is a graph on exactly `n` vertices per shore
with no `K₃,₃` (hence no `K₄,₄` or weak `F₃`) and at least
`n^(5/3)/512` edges.  This proves sharpness of the exponent for the restricted
split-fan class, not the Erdős 714 conjecture for `r=4`.
-/

open Finset SimpleGraph

namespace Erdos714SplitFan

/-- A simple graph free of `K_{s,s}` yields a `K_{s,s}`-free bipartite
double.  In particular, common row and column labels cannot coincide,
because the simple graph has no loops. -/
theorem adj_noBiclique_of_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : ℕ) (hfree : (completeBipartiteGraph (Fin s) (Fin s)).Free G) :
    NoBiclique s G.Adj := by
  classical
  intro R J hR hJ hcomp
  have hJsub : J ⊆ Erdos714KST.commonFinset G R := by
    intro b hb
    apply (Erdos714KST.mem_commonFinset G R b).2
    intro a ha
    exact (G.mem_neighborFinset b a).2 (hcomp a ha b hb).symm
  have hbig : s ≤ (Erdos714KST.commonFinset G R).card := by
    have h := card_le_card hJsub
    omega
  have hsmall := Erdos714KST.commonFinset_card_lt G hfree hR
  omega

/-- The bipartite double has exactly twice as many edges as the original
simple graph. -/
theorem adj_edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeCount G.Adj = 2 * G.edgeFinset.card := by
  classical
  have hneighbors (b : V) : commonRows G.Adj {b} = G.neighborFinset b := by
    ext a
    simp only [mem_commonRows, mem_singleton, forall_eq, G.mem_neighborFinset]
    exact G.adj_comm a b
  calc
    edgeCount G.Adj = ∑ b : V, G.degree b := by
      simp_rw [edgeCount, columnDegree, hneighbors, G.card_neighborFinset_eq_degree]
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- A `K₃,₃`-free relation is also `F₃`-free, even in the non-induced sense. -/
theorem noK33_no_inducedF3 {A B : Type*} (E : A → B → Prop)
    (hK : NoBiclique 3 E) : ¬ HasInducedF3 E := by
  intro h
  rcases h with ⟨R,S,J,z,hflag,hnonedge⟩
  exact (noBiclique_no_fan hK) ⟨R,S,J,z,hflag⟩

/-- Exponent sharpness with a concrete constant, for every `n ≥ 16` and
with exactly `n` vertices on each shore.  The stronger `K₃,₃`-freeness
also implies absence of non-induced `F₃`. -/
theorem sharp_lower_bound (n : ℕ) (hn : 16 ≤ n) :
    ∃ E : Fin n → Fin n → Prop,
      NoBiclique 3 E ∧ NoBiclique 4 E ∧ ¬ HasFan 3 E ∧ ¬ HasInducedF3 E ∧
      (1/512 : ℝ) * (n : ℝ)^(5/3 : ℝ) ≤ (edgeCount E : ℝ) := by
  classical
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hKne : K ≠ ⊥ := by
    intro heq
    have hadj : K.Adj (.inl 0) (.inr 0) := by simp [K]
    rw [heq] at hadj
    exact (SimpleGraph.bot_adj _ _).mp hadj
  obtain ⟨G, hdec, hG⟩ := exists_isExtremal_free (V := Fin n) hKne
  let : DecidableRel G.Adj := hdec
  have hfree : K.Free G := hG.1
  have hK3 : NoBiclique 3 G.Adj := adj_noBiclique_of_free G 3 hfree
  have hK4 : NoBiclique 4 G.Adj := noBiclique_mono (by norm_num : 3 ≤ 4) hK3
  have hcard : G.edgeFinset.card = extremalNumber n K := by
    simpa using card_edgeFinset_of_isExtremal_free hG
  have hedges : edgeCount G.Adj = 2 * extremalNumber n K := by
    rw [adj_edgeCount, hcard]
  have hnorm := Erdos714Triple.erdos_714_r3_bound n hn
  have hnorm' : (1/1024 : ℝ) * (n : ℝ)^(5/3 : ℝ) ≤
      (extremalNumber n K : ℝ) := by
    dsimp [K]
    norm_num at hnorm ⊢
    exact hnorm
  have hlower : (1/512 : ℝ) * (n : ℝ)^(5/3 : ℝ) ≤ (edgeCount G.Adj : ℝ) := by
    rw [hedges]
    push_cast
    linarith
  exact ⟨G.Adj, hK3, hK4, noBiclique_no_fan hK3, noK33_no_inducedF3 G.Adj hK3, hlower⟩

/-- An explicit two-sided witness: together with the universal upper bound,
this exhibits the sharp `n^(5/3)` order for the split-fan-free class. -/
theorem sharp_two_sided (n : ℕ) (hn : 16 ≤ n) :
    ∃ E : Fin n → Fin n → Prop,
      NoBiclique 4 E ∧ ¬ HasInducedF3 E ∧
      (1/512 : ℝ) * (n : ℝ)^(5/3 : ℝ) ≤ (edgeCount E : ℝ) ∧
      (edgeCount E : ℝ) ≤
        (2 + (66 : ℝ)^(1/3 : ℝ))^(1/3 : ℝ) * (n : ℝ)^(5/3 : ℝ) + 2*(n : ℝ) := by
  obtain ⟨E, hK3, hK4, hweak, hF, hlo⟩ := sharp_lower_bound n hn
  refine ⟨E, hK4, hF, hlo, ?_⟩
  apply edge_real_bound n E <;> simp_all

#print axioms adj_noBiclique_of_free
#print axioms adj_edgeCount
#print axioms noK33_no_inducedF3
#print axioms sharp_lower_bound
#print axioms sharp_two_sided

end Erdos714SplitFan
