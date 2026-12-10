import Submission.RtNext
import Submission.RtInsert

/-! Successive routing in a cut expander. After insertion, every batch reservation is a full
path, and deleting the bought edges costs at most a quarter of the original expansion. -/
namespace EG
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Rt
variable {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {s M L : ℝ}
    {P : Finset V} {batch : I → ℕ} {x y : I → V}

private theorem route_set (H : Hyp G s M L P batch x y) (S : Finset I) :
    ∃ U p, Good (G := G) (x := x) (y := y) s L P batch S U p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    -- Values of the walk family outside the processed set are never charged or reserved.
    let p : ∀ i, G.Walk (x i) (y i) := fun i => Classical.choice
      (preconnected_of_expands H.exp H.spos (x i) (y i))
    refine ⟨⊥, p, ⟨by simp, by simp, by simp, by simp, ?_, by simp, ?_, ?_⟩⟩
    · simpa [region] using H.distinct
    · simp [edgeCount]
    · intro v; simp [load, deg]; linarith only [H.spos]
  | insert i S hi ih =>
    obtain ⟨U,p,g⟩ := ih
    obtain ⟨q,hq⟩ := next_join H g hi
    exact ⟨_,_,install hi (H.ends i).1 g hq⟩

end Rt

/-- The finite packet router, including expansion of the actual unused graph. -/
theorem router : Router := by
  classical
  intro V I _ _ G s M P batch x y
  dsimp only
  intro hexp hmin hsb hM hbudget hprotect hreq hends hload hbatch hdistinct
  let b : ℝ := Fintype.card V
  let L := 10*b/s + 10
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hmin
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have long : 1 ≤ L := by dsimp [L]; linarith only [div_nonneg (by positivity : 0 ≤ 10*b) hs.le]
  have enough : 6*b/s ≤ L := calc
    _ ≤ 10*b/s := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hb) hs.le
    _ ≤ _ := by dsimp [L]; linarith
  have H : Rt.Hyp G s M L P batch x y := ⟨hexp, hmin, hsb, hM, long, enough,
    hbudget, hprotect, hreq, hends, hload, hbatch, hdistinct⟩
  obtain ⟨U,p,g⟩ := Rt.route_set H univ
  have hle : usedGraph p ≤ U := by
    intro v w h
    rw [usedGraph, fromEdgeSet_adj] at h
    obtain ⟨⟨j,hj⟩,_⟩ := h
    exact g.covered j (mem_univ _) _ hj
  refine ⟨p, fun j => g.path j (mem_univ _), fun j => g.avoid j (mem_univ _),
    fun i j => g.separate i (mem_univ _) j (mem_univ _), ?_, ?_⟩
  · intro i j hij hb'
    simpa only [Rt.region, mem_univ, if_true] using g.regions i j hij hb'
  · apply Rt.expands_diff (d := s/4) hexp _ (by linarith)
    intro v
    have hu : (U.degree v : ℝ) ≤ s/4 := by rw [← Rt.deg_eq]; exact g.degree_cap H v
    exact (by exact_mod_cast degree_le_of_le hle : ((usedGraph p).degree v : ℝ) ≤ U.degree v) |>.trans hu

end
end EG
