import FormalConjecturesUtil
import Submission.RankBound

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

open Finset Branches RankBound Erdos548.Measure

/--
Let $n\geq k+1$. Every graph on $n$ vertices with at least $\frac{k-1}{2}n+1$ edges contains every tree on $k+1$ vertices.
-/
theorem erdos_548 (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let e : Fin 1 ↪ Fin n := Fin.castLEEmb hk
    exact ⟨⟨⟨e, fun {a b} hab ↦ (hab.ne (Fin.ext (by omega))).elim⟩, e.injective⟩⟩
  | succ m =>
    by_contra hfail
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨r, hlr, hsole⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let U := univ.erase l
    have hrU : r ∈ U := mem_erase.mpr ⟨hlr.ne.symm, mem_univ _⟩
    have hcU : U.card = m + 1 := by simp [U]
    let b := Fits T G U r
    have hbad (u v : Fin n) (huv : G.Adj u v) (S : Finset (Fin n)) (hs : S ⊆ ground u v) : ¬ b u S := by
      intro hb
      have hcopy := Fits.plant (r := l) (c := r) (notMem_erase _ _) hrU
        (fun x _ hx ↦ hsole x hx) huv.symm
        (fun hv ↦ notMem_erase _ _ (hs hv)) hb
      have hg : insert l U = univ := insert_erase (mem_univ l)
      rw [hg] at hcopy
      exact hfail hcopy.contained
    have hw (u v : Fin n) (huv : G.Adj u v) :
        mass (ground u v) (miss (b u)) = (n - 1).factorial := by
      rw [mass_missing (hbad u v huv)]
      have hv : v ∈ univ.erase u := mem_erase.mpr ⟨huv.ne.symm, mem_univ _⟩
      simp only [ground, card_erase_of_mem hv, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
      congr 1; omega
    have hscore : score G b = (2 * G.edgeFinset.card) * (n - 1).factorial := by
      unfold score eSum
      calc
        _ = ∑ u, G.degree u * (n - 1).factorial := by
          refine sum_congr rfl (fun u _ ↦ ?_)
          rw [← G.card_neighborFinset_eq_degree u]
          exact sum_const_nat fun v hv ↦ hw u v ((G.mem_neighborFinset u v).mp hv)
        _ = _ := by rw [← sum_mul, G.sum_degrees_eq_twice_card_edges]
    have he := score_bound G T hT.isAcyclic U r hrU
    rw [show score G (Fits T G U r) = score G b from rfl, hscore, hcU, Fintype.card_fin] at he
    simp only [Nat.add_sub_cancel] at he
    rw [← Nat.mul_assoc] at he
    have hn := Nat.le_of_mul_le_mul_right he (Nat.factorial_pos _)
    have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hcard] at H
    have hh : 2 * (G.edgeFinset.card : ℚ) ≤ (m : ℚ) * n := by exact_mod_cast hn
    push_cast at H
    linarith

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
