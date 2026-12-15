import Submission.ForestExtremal
import Submission.C4Complete

/-!
# Small bipartite graphs

The only cyclic bipartite graph on at most four vertices is a four-cycle.
This reduces the small-order cases of Erdős 713 to the established forest
and C₄ asymptotics.
-/

open Filter SimpleGraph

namespace SmallGraphs713

open scoped Classical in
/-- A copy of C₄ in a bipartite graph is induced: the two possible chords
would create triangles. -/
theorem c4_copy_is_induced {V : Type*} {G : SimpleGraph V}
    (hb : G.IsBipartite) (f : (cycleGraph 4).Copy G) :
    ∀ i j : Fin 4, G.Adj (f i) (f j) → (cycleGraph 4).Adj i j := by
  obtain ⟨c⟩ := hb
  have h01 : c (f 0) ≠ c (f 1) := c.valid (f.toHom.map_adj (by decide))
  have h21 : c (f 2) ≠ c (f 1) := c.valid (f.toHom.map_adj (by decide))
  have h10 : c (f 1) ≠ c (f 0) := h01.symm
  have h30 : c (f 3) ≠ c (f 0) := c.valid (f.toHom.map_adj (by decide))
  have h02 : c (f 0) = c (f 2) := by
    apply Fin.ext
    have h0 := (c (f 0)).isLt
    have h1 := (c (f 1)).isLt
    have h2 := (c (f 2)).isLt
    omega
  have h13 : c (f 1) = c (f 3) := by
    apply Fin.ext
    have h0 := (c (f 0)).isLt
    have h1 := (c (f 1)).isLt
    have h3 := (c (f 3)).isLt
    omega
  intro i j hij
  have hc := c.valid hij
  fin_cases i <;> fin_cases j <;> try { decide } <;> simp_all

open scoped Classical in
/-- A cyclic bipartite graph on at most four vertices has order four and is
isomorphic to C₄. -/
theorem cyclic_bipartite_small (q : ℕ) (G : SimpleGraph (Fin q))
    (hq : q ≤ 4) (hb : G.IsBipartite) (hn : ¬ G.IsAcyclic) :
    q = 4 ∧ Nonempty (cycleGraph 4 ≃g G) := by
  classical
  obtain ⟨v, p, hp, _⟩ := SimpleGraph.exists_girth_eq_length.mpr hn
  have hp_le : p.length ≤ q := by
    have ht := hp.support_nodup.length_le_card
    simpa [List.length_tail, p.length_support] using ht
  have h3 : p.length ≠ 3 := by
    intro hlen
    have hc : cycleGraph 3 ⊑ G :=
      cycleGraph_isContained_iff (by decide) |>.2 ⟨v, p, hp, hlen⟩
    have hcf : G.CliqueFree 3 := hb.cliqueFree (by decide)
    have hnot : ¬ G.CliqueFree 3 := (not_cliqueFree_iff_top_isContained 3).2 (by
      simpa only [cycleGraph_three_eq_top] using hc)
    exact hnot hcf
  have hp4 : p.length = 4 := by have := hp.three_le_length; omega
  have hq4 : q = 4 := by omega
  have hc4 : cycleGraph 4 ⊑ G :=
    cycleGraph_isContained_iff (by decide) |>.2 ⟨v, p, hp, hp4⟩
  subst q
  obtain ⟨f⟩ := hc4
  have hf : Function.Bijective f := ⟨f.injective, Finite.surjective_of_injective f.injective⟩
  refine ⟨rfl, ⟨{ toEquiv := Equiv.ofBijective f hf, map_rel_iff' := ?_ }⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j
  exact ⟨c4_copy_is_induced hb f i j, f.toHom.map_adj⟩

end SmallGraphs713

namespace Erdos713

open scoped Classical in
/-- The assertion of Erdős 713(i) holds for every bipartite graph with at
most four vertices. -/
theorem erdos_713.parts.i_of_le_four :
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), q ≤ 4 → G.IsBipartite →
      2 ≤ G.edgeFinset.card → ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  intro q G hq hb he
  by_cases ha : G.IsAcyclic
  · exact Indep713Forest.forest_power_valid G ha he
  · obtain ⟨_, ⟨e⟩⟩ := SmallGraphs713.cyclic_bipartite_small q G hq hb ha
    have hcongr (n : ℕ) : extremalNumber n G = extremalNumber n (cycleGraph 4) :=
      (extremalNumber_congr_right e).symm
    refine ⟨3 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩
    simpa only [hcongr] using C4Complete.cycleGraph_four_equivalent

end Erdos713
