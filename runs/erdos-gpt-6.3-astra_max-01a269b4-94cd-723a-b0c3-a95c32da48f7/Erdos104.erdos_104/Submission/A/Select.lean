import Submission.A.Case

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu
variable {P Q : Draw → System → Prop}

namespace SelectAux

/-- Anchor the first coordinate, retaining the original system for the witnesses
and the predicate `P`. Each retained edge dominates its partner in the same column. -/
lemma rows (h : Dense P) : Dense (fun d F =>
    ∃ E, Good d E ∧ E.Nonempty ∧ P d E ∧ F ⊆ E ∧
      ∃ i, ∀ e ∈ F, ∃ t ∈ E, fst t = i ∧ mid e = mid t ∧ d.g t ≤ d.g e) := by
  apply h.anchored
  intro d E hg he hp
  refine ⟨fst, le_max_left _ _, d.g, fun e t => mid e = mid t, ?_,
    mid, (le_max_left _ _).trans (le_max_right _ _), hg.slim.1, fun _ _ _ _ h => h⟩
  exact fun _ hs _ hi => ⟨E, hg, he, hp, hs, hi⟩

lemma deficit {d : Draw} {E : System} (hg : Good d E) (ho : Opp d E)
    {t : Edge} {i j : ℕ} {g : ℝ} (ht : t ∈ E) (hx : fst t = i) (hy : mid t = j)
    (hle : d.g t ≤ g) :
    0 ≤ 4 - len (d.a i - d.b j)^2 ∧ 4 - len (d.a i - d.b j)^2 ≤ 4 * g^2 := by
  have heq : 4 - len (d.a i - d.b j)^2 = d.anti t ^ 2 := by
    rw [← hx, ← hy, ← chord (hg.reg t ht).ia (hg.reg t ht).ib, add_sub_cancel_left]
  rw [heq]
  have ha : d.anti t ≤ 2 * g := (ho t ht).1.trans (by gcongr)
  refine ⟨sq_nonneg _, ?_⟩
  calc
    _ ≤ (2 * g)^2 := pow_le_pow_left₀ (len_nn _) ha 2
    _ = 4 * g^2 := by ring

end SelectAux

theorem rect (h : Dense P) (a : ∀ d E, Good d E → P d E →
    Cluster (1/100) d E ∧ Opp d E)
    (f : ∀ d E, Good d E → E.Nonempty → P d E → ∀ F ⊆ E, F.Nonempty → Rect d F → Q d F) :
    Dense Q := by
  -- Anchor a column within the dense subsystem already anchored at row i.
  apply (SelectAux.rows h).anchored
  rintro d F hg _ ⟨E, hE, hn, hp, hF, i, hi⟩
  refine ⟨mid, (le_max_left _ _).trans (le_max_right _ _), d.g, fun e u => fst e = fst u,
    ?_, fst, le_max_left _ _, ApiAux.revPair hg.slim.1, fun _ _ _ _ h => h⟩
  rintro G hG hne ⟨j, hj⟩
  obtain ⟨hc, ho⟩ := a d E hE hp
  refine f d E hE hn hp G (Finset.Subset.trans hG hF) hne ⟨d.a i, d.b j, ?_⟩
  intro e he
  -- The column partner u still has a row partner v, the opposite corner.
  obtain ⟨t, ht, xt, yt, gt⟩ := hi e (hG he)
  obtain ⟨u, hu, yu, xu, gu⟩ := hj e he
  obtain ⟨v, hv, xv, yv, gv⟩ := hi u hu
  have h₁ := SelectAux.deficit hE ho ht xt yt.symm gt
  have h₂ := SelectAux.deficit hE ho (hF hu) xu.symm yu gu
  have h₃ := SelectAux.deficit hE ho hv xv (yv.symm.trans yu) (gv.trans gu)
  refine ⟨?_, ?_, h₁.1, h₁.2, h₂.1, h₂.2, h₃⟩
  · rw [← xt]
    exact (hc t ht e (hF (hG he))).2.1
  · rw [← yu]
    exact (hc u (hF hu) e (hF (hG he))).2.2.1

end Erdos104.A
