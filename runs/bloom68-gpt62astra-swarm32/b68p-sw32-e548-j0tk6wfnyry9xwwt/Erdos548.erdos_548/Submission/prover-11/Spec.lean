import FormalConjecturesUtil
import Submission.Assemble11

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
    let z : Fin n := ⟨0, by omega⟩
    have : Subsingleton (Fin (0 + 1)) := (inferInstance : Subsingleton (Fin 1))
    exact ⟨⟨⟨fun _ ↦ z, fun {a b} hab ↦ (hab.ne (Subsingleton.elim ..)).elim⟩,
      fun _ _ _ ↦ Subsingleton.elim ..⟩⟩
  | succ t =>
    by_contra hf
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hp, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let A : Finset (Fin (t+1+1)) := Finset.univ.erase l
    have hr : p ∈ A := Finset.mem_erase.mpr ⟨hp.ne.symm, Finset.mem_univ _⟩
    have hcard : A.card = t+1 := by simp [A]
    have hn (u v) (huv : G.Adj u v) (S) (hs : S ⊆ Proof11.ground u v) :
        ¬ Proof11.Fit T G A p u S := by
      rintro ⟨f, hfu, hi, he, ho⟩
      have hA (x : _) : x ∈ A ↔ x ≠ l := by simp [A]
      have hav (a) (ha : a ∈ A) : f a ≠ v := by
        by_cases hh : a = p
        · simpa [hh, hfu] using huv.ne
        · intro h
          have hmem := hs (ho a ha hh)
          simp [Proof11.ground, h] at hmem
      let F (a : Fin (t+1+1)) := if a = l then v else f a
      apply hf
      refine ⟨⟨⟨F, ?_⟩, ?_⟩⟩
      · intro a b hab
        by_cases ha : a = l
        · subst a; have hb := huniq b hab; subst b
          simpa [F, hp.ne.symm, hfu] using huv.symm
        by_cases hb : b = l
        · subst b; have ha' := huniq a hab.symm; subst a
          simpa [F, hp.ne.symm, hfu] using huv
        simpa [F, ha, hb] using he a ((hA _).2 ha) b ((hA _).2 hb) hab
      · intro a b h
        by_cases ha : a = l <;> by_cases hb : b = l
        · exact ha.trans hb.symm
        · exact (hav b ((hA _).2 hb) (by simpa [F, ha, hb] using h.symm)).elim
        · exact (hav a ((hA _).2 ha) (by simpa [F, ha, hb] using h)).elim
        · exact hi a ((hA _).2 ha) b ((hA _).2 hb) (by simpa [F, ha, hb] using h)
    have hb := Proof11.mass_bound T G hT.isAcyclic A p hr
    rw [Proof11.mass_full G hn, hcard, Fintype.card_fin] at hb
    push_cast at H hb
    nlinarith

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
