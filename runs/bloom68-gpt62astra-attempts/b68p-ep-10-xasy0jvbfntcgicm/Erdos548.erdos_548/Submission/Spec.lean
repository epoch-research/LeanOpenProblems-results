import FormalConjecturesUtil
import Submission.Charge
import Submission.TreeShape

/-!
# Erdős Problem 548

*References:*
- [erdosproblems.com/548](https://www.erdosproblems.com/548)
- [BrDo96] Brandt, Stephan and Dobson, Edward, *The Erdős-Sós conjecture for graphs of girth {$5$}*.
  Discrete Math. (1996), 411-414.
- [Er78] Erdős, Paul, *Problems and results in combinatorial analysis and combinatorial number
  theory*. Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and
  Computing (Florida Atlantic Univ., Boca Raton, Fla., 1978) (1978), 29-40.
- [ErGa59] Erdős, P. and Gallai, T., *On maximal paths and circuits of graphs*. Acta Math. Acad.
  Sci. Hungar. (1959), 337-356 (unbound insert).
- [SaWo97] Saclé, Jean-François and Woźniak, Mariusz, *The Erdős-Sós conjecture for graphs without
  {$C_4$}*. J. Combin. Theory Ser. B (1997), 367-372.
- [WLL00] Wang, Min and Li, Guo-jun and Liu, Ai-de, *A result of Erdős-Sós conjecture*. Ars Combin.
  (2000), 123-127.
- [YiLi04] Yin, Jian-hua and Li, Jiong-sheng, *The Erdős-Sós conjecture for graphs whose complements
  contain no {$C_4$}*. Acta Math. Appl. Sin. Engl. Ser. (2004), 397-400.
-/

open SimpleGraph

namespace Erdos548

/--
Let $n\geq k+1$. Every graph on $n$ vertices with at least $\frac{k-1}{2}n+1$ edges contains every tree on $k+1$ vertices.
-/
theorem erdos_548 (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let w : Fin n := ⟨0, by omega⟩
    let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨⟨⟨fun _ ↦ w, ?_⟩, fun _ _ _ ↦ Subsingleton.elim ..⟩⟩
    intro a b hab
    exact (hab.ne (Subsingleton.elim ..)).elim
  | succ k =>
    obtain ⟨t, hsize, hext⟩ := E548.leaf_shape T hT G
    by_contra hbad
    -- A successful prefix at an arc would leave its head available for the last leaf.
    have hc (x y : Fin n) (hxy : G.Adj x y) : E548.charge G t x y = 1 := by
      apply E548.risk_all_bad
      intro S hS hf
      have hx : x ∉ S := fun h ↦ by simpa [E548.pool] using hS h
      have hy : y ∉ S := fun h ↦ by simpa [E548.pool] using hS h
      exact hbad (hext x y S hxy hx hy hf)
    have heq : E548.total G t = 2 * (G.edgeSet.ncard : ℚ) := by
      unfold E548.total
      calc
        _ = ∑ x, ∑ _y ∈ G.neighborFinset x, (1 : ℚ) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
          exact hc x y ((G.mem_neighborFinset _ _).mp hy)
        _ = ∑ x, (G.degree x : ℚ) := by simp
        _ = _ := by
          rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card,
            Set.fintypeCard_eq_ncard, Nat.cast_mul, Nat.cast_ofNat]
    have hle := E548.total_le G t
    rw [heq, Fintype.card_fin] at hle
    rw [Fintype.card_fin] at hsize
    rw [show t.edges = k by omega] at hle
    push_cast at H
    linarith

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
