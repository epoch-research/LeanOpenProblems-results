import FormalConjecturesUtil
import Submission.SeriesFinal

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
    let y : Fin n := ⟨0, by omega⟩
    exact ⟨⟨⟨fun _ ↦ y, fun {a b} hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩,
      fun a b _ ↦ Subsingleton.elim a b⟩⟩
  | succ k =>
    by_contra hf
    have hz := Series548.score_zero_of_not_contains hf
    have hb := Series548.all_bound G (by simpa using (show 2 ≤ n by omega)) _ _ T hT
      (Fintype.card_fin _) (by omega)
    simp only [hz, zero_add, Fintype.card_fin] at hb
    have hm : k * n < 2 * G.edgeSet.ncard := by
      push_cast at H
      exact_mod_cast (show (k:ℚ)*n < 2 * (G.edgeSet.ncard:ℚ) by linarith)
    have hn : n.factorial = n * (n-1).factorial := by
      cases n with
      | zero => omega
      | succ n => simp [Nat.factorial_succ]
    rw [show k+1+1-2=k by omega, hn, ← Nat.mul_assoc] at hb
    exact (Nat.mul_lt_mul_of_pos_right hm (Nat.factorial_pos _)).not_ge hb

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
