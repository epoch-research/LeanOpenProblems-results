import FormalConjecturesUtil
import Submission.Mass13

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
    let _ : Subsingleton (Fin (0+1)) := ⟨fun a b => Fin.ext (by omega)⟩
    let e : Fin 1 ↪ Fin n := Fin.castLEEmb hk
    exact ⟨⟨⟨e, fun {a b} hab => (hab.ne (Subsingleton.elim a b)).elim⟩, e.injective⟩⟩
  | succ k =>
    by_contra hn
    obtain ⟨l,hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨r,hlr,hr⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let U := Finset.univ.erase l
    have hrmem : r ∈ U := Finset.mem_erase.mpr ⟨hlr.ne.symm, Finset.mem_univ _⟩
    have hb := Mass13.forest_bound G T hT.isAcyclic U r hrmem
    have hfail : ∀ u v, G.Adj u v → ∀ S ⊆ Mass13.Xuv u v, ¬Root13.Fits T G U r u S := by
      intro u v huv S hs h
      have hv : v ∉ S := fun hv => (by simp [Mass13.Xuv] : v ∉ Mass13.Xuv u v) (hs hv)
      have extended := Root13.addRoot (B := U) (by simp [U]) hrmem
        (fun i _ hi => hr i hi) huv.symm hv h
      apply hn
      apply Root13.Fits.contained
      simpa [U] using extended
    rw [Mass13.mass_full G hfail] at hb
    have hcard : U.card = k+1 := by simp [U]
    rw [hcard, Fintype.card_fin] at hb
    push_cast at hb H
    linarith

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
