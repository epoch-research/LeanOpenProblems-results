import FormalConjecturesUtil
import Submission.Bound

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
    let e : Fin (0+1) ↪ Fin n := Fin.castLEEmb hk
    exact ⟨⟨⟨e, fun {a b} hab ↦ False.elim (hab.ne (Subsingleton.elim a b))⟩, e.injective⟩⟩
  | succ k =>
    by_contra hout
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨r, har, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let B := Finset.univ.erase l
    have hr : r ∈ B := Finset.mem_erase.mpr ⟨har.ne.symm, Finset.mem_univ r⟩
    have hb := Bound.score_le T G hT.isAcyclic B r hr
    have bad (u v : Fin n) (huv : G.Adj u v) :
        Hit.tau (Bound.ground u v) (Rooted.Realizes T G B r u) = 1 := by
      apply Hit.tau_false_of
      intro S hs hreal
      have hv : v ∉ S := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
      have hcopy := Rooted.Realizes.addRoot (B := B) (r := l) (by simp [B]) hr
        (fun i _ hi => huniq i hi) huv.symm hv hreal
      rw [show insert l B = Finset.univ from Finset.insert_erase (Finset.mem_univ l)] at hcopy
      exact hout hcopy.of_univ
    have hscore : Bound.score T G B r = ∑ u, (G.degree u : ℚ) := by
      unfold Bound.score
      apply Finset.sum_congr rfl; intro u _
      calc
        _ = ∑ _v ∈ G.neighborFinset u, (1 : ℚ) := Finset.sum_congr rfl
          fun v hv => bad u v ((G.mem_neighborFinset u v).mp hv)
        _ = _ := by simp [G.card_neighborFinset_eq_degree]
    have hc : B.card = k+1 := by simp [B, Finset.card_erase_of_mem]
    have hed : (∑ u, G.degree u) = 2 * G.edgeSet.ncard := by
      simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using
        G.sum_degrees_eq_twice_card_edges
    rw [hscore, ← Nat.cast_sum, hed, hc, Fintype.card_fin] at hb
    push_cast at H hb
    linarith

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
