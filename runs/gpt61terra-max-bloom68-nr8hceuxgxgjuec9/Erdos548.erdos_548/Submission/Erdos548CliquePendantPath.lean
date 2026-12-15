import Submission.Erdos548CliqueLeaf

/-!
A clique with an attached path of length two contains any target graph
with a corresponding pendant two-edge path. This is non-induced containment.
-/

open SimpleGraph Erdos548LeafExtension
open scoped Classical

namespace Erdos548CliquePendantPath

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Embed a target with a pendant path `r-p-l` into a clique on all other
target vertices, anchored at `r`, plus an attached host path `w-a-b`. -/
theorem clique_plus_pendant_path_contains
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (l p r : V) (hl : T.Adj l p ∧ ∀ y, T.Adj l y → y = p)
    (hp : T.Adj p r ∧ ∀ y, T.Adj p y → y = l ∨ y = r) (hrl : r ≠ l)
    (S : Finset W) (hcard : S.card + 2 = Fintype.card V)
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (w a b : W) (hw : w ∈ S) (ha : a ∉ S) (hb : b ∉ S)
    (hwa : G.Adj w a) (hab : G.Adj a b) : T.IsContained G := by
  classical
  let V' := {x : V // x ≠ l}
  let T' : SimpleGraph V' := withoutVertex T l
  let p' : V' := ⟨p,hl.1.ne'⟩
  let r' : V' := ⟨r,hrl⟩
  have hpr : T'.Adj p' r' := hp.1
  have huniq : ∀ y : V', T'.Adj p' y → y = r' := by
    intro y hy
    have hy' : T.Adj p y.val := hy
    rcases hp.2 y.val hy' with hyl | hyr
    · exact (y.property hyl).elim
    · exact Subtype.ext hyr
  let Y := {x : V' // x ≠ p'}
  let r'' : Y := ⟨r',hpr.ne'⟩
  have hVcard : Fintype.card V' + 1 = Fintype.card V := by
    dsimp [V']
    rw [Fintype.card_subtype_compl (fun x : V => x = l),Fintype.card_subtype_eq]
    omega
  have hYcard : Fintype.card Y + 1 = Fintype.card V' := by
    dsimp [Y]
    rw [Fintype.card_subtype_compl (fun x : V' => x = p'),Fintype.card_subtype_eq]
    omega
  have hcod : Fintype.card ↥S = S.card := Fintype.card_coe S
  let e0 : Y ≃ ↥S := Fintype.equivOfCardEq (by omega)
  let e : Y ≃ ↥S := e0.trans (Equiv.swap (e0 r'') ⟨w,hw⟩)
  have hanchor : e r'' = ⟨w,hw⟩ := by simp [e]
  let f : (withoutVertex T' p').Copy G := {
    toHom := ⟨fun x => (e x).val, by
      intro x y hxy
      have hne : (e x).val ≠ (e y).val := by
        intro he
        exact hxy.ne (e.injective (Subtype.ext he))
      exact hclique (e x).val (e x).property (e y).val (e y).property hne⟩
    injective' := by
      intro x y he
      exact e.injective (Subtype.ext he) }
  have hroot : f r'' = w := congrArg Subtype.val hanchor
  have hattach : G.Adj (f ⟨r',hpr.ne'⟩) a := by
    change G.Adj (f r'') a
    rw [hroot]
    exact hwa
  have hfreea : ∀ z, f z ≠ a := by
    intro z he
    have hz : f z ∈ S := (e z).property
    rw [he] at hz
    exact ha hz
  let f' : T'.Copy G := extendCopy T' G p' r' hpr huniq f a hattach hfreea
  have hpmap : f' p' = a := by simp [f']
  have hattachb : G.Adj (f' ⟨p,hl.1.ne'⟩) b := by
    change G.Adj (f' p') b
    rw [hpmap]
    exact hab
  have hfreeb : ∀ z, f' z ≠ b := by
    intro z
    by_cases hz : z = p'
    · subst z
      rw [hpmap]
      exact hab.ne
    · have hh : f' z = f ⟨z,hz⟩ := by simp [f',hz]
      rw [hh]
      intro he
      have hm : f ⟨z,hz⟩ ∈ S := (e ⟨z,hz⟩).property
      rw [he] at hm
      exact hb hm
  exact ⟨extendCopy T G l p hl.1 hl.2 f' b hattachb hfreeb⟩

#print axioms clique_plus_pendant_path_contains

end Erdos548CliquePendantPath
