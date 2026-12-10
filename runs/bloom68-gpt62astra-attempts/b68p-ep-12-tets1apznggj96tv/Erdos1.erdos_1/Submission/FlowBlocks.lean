import Submission.FlowChart
import Submission.FlowPaths

/-!
# The height blocks used in the disproof

The coefficients of the height functional are zero at the star coordinate
and one at each deviation coordinate. Relabeling the chart by `Fin d` then
gives the `HasBlock` interface used by `FlowGlue`.
-/

namespace Erdos1.TreeFlow
open Matrix

theorem hasBlock_of_pos (r : ℕ) (hr : 0 < r) : HasBlock r := by
  classical
  obtain ⟨t, hp, hp', hh⟩ := exists_height_tree r hr
  obtain ⟨B, hdet, hout⟩ := exists_chart t
  let g : t.S → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)
  let e := (Fintype.equivFin t.S).symm
  refine ⟨Fintype.card t.S, B.submatrix e e, g ∘ e, ?_, ?_, ?_⟩
  · simpa only [det_submatrix_equiv_self] using
      (show |B.det| ≤ (3 : ℚ)/4 by rw [hdet, abs_le]; constructor <;> linarith)
  · intro i
    cases he : e i <;> simp [Function.comp_apply, he, g]
  · intro z hz hshort
    let u : t.S → ℤ := z ∘ e.symm
    let v : t.S → ℚ := fun i => (u i : ℚ)
    have he : (fun i => (z i : ℚ)) ᵥ* B.submatrix e e = (v ᵥ* B) ∘ e :=
      submatrix_vecMul_equiv B (fun i => (z i : ℚ)) e e
    rw [he, hout] at hshort
    rw [he, comp_equiv_dotProduct_comp_equiv, hout]
    have hs (i : t.S) : |t.output v i| < 1 := by simpa using hshort (e.symm i)
    have hn : u (.inl ()) ≠ 0 ∨ u ∘ Sum.inr ≠ 0 := by
      by_contra! h
      apply hz
      have hu : u = 0 := by
        funext i
        rcases i with ⟨⟩ | j
        · exact h.1
        · exact congrFun h.2 j
      funext i
      simpa [u] using congrFun hu (e i)
    have h := hh (u (.inl ())) (u ∘ Sum.inr) hn (hs (.inl ())) (fun i => hs (.inr i))
    simpa [Tree.output, g, dotProduct, Fintype.sum_sum_type, v, Function.comp_def] using h

end Erdos1.TreeFlow
