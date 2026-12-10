import FormalConjecturesUtil
import Submission.Containment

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
    have : Subsingleton (Fin (0 + 1)) := Fintype.card_le_one_iff_subsingleton.mp (by simp)
    let y : Fin n := ⟨0, by omega⟩
    let f : T →g G := ⟨fun _ => y, fun h => False.elim (h.ne (Subsingleton.elim _ _))⟩
    exact ⟨f.toCopy fun _ _ _ => Subsingleton.elim _ _⟩
  | succ k =>
    apply ES548.contained_of_density T G hT (by simp)
    have hq : (k : ℚ) * n < 2 * (G.edgeSet.ncard : ℚ) := by
      push_cast at H
      linarith
    have hd : k * n < 2 * G.edgeSet.ncard := by exact_mod_cast hq
    simpa using hd

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
