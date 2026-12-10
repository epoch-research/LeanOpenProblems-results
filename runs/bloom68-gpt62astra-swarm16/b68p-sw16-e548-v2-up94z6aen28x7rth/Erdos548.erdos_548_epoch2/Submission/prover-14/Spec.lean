import FormalConjecturesUtil
import Submission.QBad
import Submission.QGood
import Submission.QBase
import Submission.QInduct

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
  obtain rfl | hkp := Nat.eq_zero_or_pos k
  · exact Queue548.singleton_copy (by omega) T G
  let count {A : Type} [Fintype A] (S : SimpleGraph A) := Nat.card (Queue548.Arr S G)
  let B := 2 * G.edgeSet.ncard * (n - 1).factorial
  let L := n.factorial
  have hb {A : Type} [Fintype A] (S : SimpleGraph A) (_ : S.IsTree) (hA : Fintype.card A = 2) :
      B ≤ count S := by
    simpa [count,B] using Queue548.base_count G S hA
  have hs {A : Type} [Fintype A] (S : SimpleGraph A) (hS : S.IsTree) (h3 : 3 ≤ Fintype.card A)
      (v : A) (hv : S.degree v = 1) : count (S.induce ({v}ᶜ : Set A)) ≤ count S + L := by
    obtain ⟨w,hw,hu⟩ := S.degree_eq_one_iff_existsUnique_adj.mp hv
    let C : Set A := {v}ᶜ
    let p : C := ⟨w,hw.ne.symm⟩
    have hCt : (S.induce C).IsTree :=
      ⟨hS.connected.induce_compl_singleton_of_degree_eq_one hv,hS.isAcyclic.induce C⟩
    have h2 : 2 ≤ Fintype.card C := by
      dsimp [C]; rw [Fintype.card_compl_set]; simp; omega
    let P : Queue548.Arr (S.induce C) G → Prop := Queue548.Bad p
    have hbad := Queue548.bad_le (G:=G) hCt p h2
    have hgood := Queue548.good_le (G:=G) hS h3 hw hu
    have he := Nat.card_congr (Equiv.sumCompl P)
    rw [Nat.card_sum] at he
    change Nat.card {s // P s} ≤ _ at hbad
    change Nat.card {s // ¬ P s} ≤ _ at hgood
    change Nat.card (Queue548.Arr (S.induce C) G) ≤ Nat.card (Queue548.Arr S G) + n.factorial
    simp only [Fintype.card_fin] at hbad
    omega
  have hc := Queue548.tree_leaf_bound (@count) B L (fun S t h₂ ↦ hb S t h₂)
    (fun S t h₃ v hv ↦ hs S t h₃ v hv) T hT (by simp; omega)
  have hp := Queue548.seed_gt_losses hkp (by omega : 0 < n) H
  dsimp [B, L, count] at hc
  rw [Fintype.card_fin] at hc
  have hn : 0 < Nat.card (Queue548.Arr T G) := by
    rw [show k + 1 - 2 = k - 1 by omega] at hc
    omega
  exact (Nat.card_pos_iff.mp hn).1.map (fun s ↦ s.f)

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
