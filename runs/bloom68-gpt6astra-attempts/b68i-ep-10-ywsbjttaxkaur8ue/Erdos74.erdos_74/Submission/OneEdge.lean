import Submission.RootedFactor
import Submission.SquareColoring

/-! Restoring one edge halves the available odd-cycle palette. -/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

lemma CycleAdj.symm {D : ℕ} {a b : ℤ} (h : CycleAdj D a b) : CycleAdj D b a := by
  unfold CycleAdj at *
  tauto

lemma OddBound.mono {G : SimpleGraph V} {m n : ℕ} (h : OddBound G n) (hmn : m ≤ n) :
    OddBound G m := by
  intro v w hw
  exact hmn.trans (h v w hw)

lemma OddBound.of_le {G H : SimpleGraph V} {n : ℕ} (h : OddBound G n) (hHG : H ≤ G) :
    OddBound H n := by
  intro v w hw
  simpa only [Walk.length_mapLe] using h v (w.mapLe hHG) (by simpa using hw)

/-- If adding one edge creates no short odd closed walk, a coloring by the
`(2D+1)`-cycle can be replaced by one by the `(D+1)`-cycle. -/
theorem one_edge {G : SimpleGraph V} (D : ℕ) (hD : 2 ≤ D) (hEven : Even D)
    (u v : V) (hbound : OddBound G (D + 1))
    (hc : CycleColorable (G.deleteEdges {s(u,v)}) (2 * D)) :
    CycleColorable G D := by
  classical
  by_cases huv : G.Adj u v
  · let H := G.deleteEdges {s(u,v)}
    obtain ⟨F, hFsq, hFu, hFadj, hFt⟩ := rooted_factor H D hD hEven u hc
    have ht : Odd ((F v).1 + (F v).2) ∨ (F v).1 + (F v).2 = (D : ℤ) := by
      apply hFt v
      intro w hw
      let p : G.Walk u u := (w.mapLe (G.deleteEdges_le _)).concat huv.symm
      have hp : p.length = w.length + 1 := by simp [p]
      have hpo : Odd p.length := by rw [hp]; exact hw.add_one
      have hb := hbound u p hpo
      rw [hp] at hb
      omega
    obtain ⟨c, hcRange, hcAdj, hcuv⟩ := square_color D hD hEven (F v) (hFsq v) ht
    refine ⟨fun x => c (F x), fun x => hcRange _ (hFsq x), ?_⟩
    intro x y hxy
    by_cases he : s(x,y) = s(u,v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [hFu] using hcuv
      · simpa only [hFu] using hcuv.symm
    · exact hcAdj _ _ (hFsq x) (hFsq y) (hFadj (by
        exact SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩))
  · have hdel : G.deleteEdges {s(u,v)} = G := by
      ext x y
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro hxy he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv hxy
      · exact huv hxy.symm
    rw [hdel] at hc
    exact cycleColorable_mono (by omega) hD hEven (even_two.mul_right D) hc

end Erdos74Proof
