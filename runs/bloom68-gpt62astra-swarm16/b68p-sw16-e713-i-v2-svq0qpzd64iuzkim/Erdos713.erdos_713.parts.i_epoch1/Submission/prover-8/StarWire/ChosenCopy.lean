import Submission.StarMass
import Submission.StarWire.OneTurnStates
import Submission.WireAssembly

/-! # A single eight-matching supports the cheap seven-wire graph

We first expose the eighteen labels of the ordinary endpoint stars. The low-link
flag avoids both same-shore diagonals, and disjointness of the rectangular shores
excludes all cross-shore collisions. Restriction of these labels to the wire
selectors agrees with the atom endpoints, so seven individually private routes
can be chosen disjointly by the ordinary assembly theorem.
-/

noncomputable section

namespace Erdos713.ChosenCopy

open OneTurnStates (leaf)
open StarAtom StarBip Function WireAssembly

/-- Restrict the ordered eight leaves to the four tracks of one wire. -/
def σ (j : Fin 7) : Fin 4 ↪ Fin 8 :=
  ((leaf 3).symm.toEmbedding.trans (WireGraph.selector j).optionMap).trans (leaf 7).toEmbedding

@[simp] theorem σ_leaf (j : Fin 7) (a : Option (Fin 3)) :
    σ j (leaf 3 a) = leaf 7 (WireGraph.track j a) := by
  simp [σ, WireGraph.track]

variable {P : Type*} {A B : Finset P} {L : Links (↥A) (↥B)}
variable {G : SimpleGraph P} {s r : ℝ} {u : A} {v : B} {w : Fin 8 → B × A}

private def ep (u : A) (v : B) (w : Fin 8 → B × A) : Ep → P
  | (false, none) => u.val
  | (true, none) => v.val
  | (false, some a) => (w (leaf 7 a)).1.val
  | (true, some a) => (w (leaf 7 a)).2.val

private theorem ep_injective (hAB : Disjoint A B) (hL : L ≤ WireRect.lowLinks G.Adj A B s r)
    (hm : w ∈ matchings (L u v) 8) : Injective (ep u v w) := by
  have sep (a : A) (b : B) : (a : P) ≠ b :=
    Finset.disjoint_iff_ne.mp hAB _ a.property _ b.property
  obtain ⟨h, hx, hy⟩ := mem_matches.mp hm
  have h1 (i) : (u : P) ≠ (w i).2 := (WireRect.lowLinks_flag hL (h i)).2.2.2.1
  have h2 (i) : ((w i).1 : P) ≠ v := (WireRect.lowLinks_flag hL (h i)).2.2.2.2
  rintro ⟨(_|_), (_|a)⟩ ⟨(_|_), (_|b)⟩ e <;> simp only [ep] at e
  · rfl
  · exact (sep _ _ e).elim
  · exact (sep _ _ e).elim
  · exact (h1 _ e).elim
  · exact (sep _ _ e.symm).elim
  · cases (leaf 7).injective (hx (Subtype.ext e)); rfl
  · exact (h2 _ e).elim
  · exact (sep _ _ e.symm).elim
  · exact (sep _ _ e.symm).elim
  · exact (h2 _ e.symm).elim
  · rfl
  · exact (sep _ _ e.symm).elim
  · exact (h1 _ e.symm).elim
  · exact (sep _ _ e).elim
  · exact (sep _ _ e).elim
  · cases (leaf 7).injective (hy (Subtype.ext e)); rfl

private theorem ep_spokes (hL : L ≤ WireRect.lowLinks G.Adj A B s r)
    (hm : w ∈ matchings (L u v) 8) : EndSpokes G (ep u v w) := by
  have h (a) := WireRect.lowLinks_flag hL ((mem_matches.mp hm).1 (leaf 7 a))
  rintro (_|_) a
  · exact (h a).1
  · exact (h a).2.2.1.symm

private def atom (hm : w ∈ matchings (L u v) 8) (j : Fin 7) :=
  mkAtom L u v (w ∘ σ j) (comp_mem_matchings hm (σ j))

private theorem left_sub (hm : w ∈ matchings (L u v) 8) (j : Fin 7) :
    OneTurnStates.labL ((bip L).left (atom hm j)) = sub (ep u v w) false j := by
  funext a; cases a with
  | none => rfl
  | some a => change ((w (σ j (leaf 3 a))).1 : P) = (w (leaf 7 (WireGraph.track j a))).1; rw [σ_leaf]

private theorem right_sub (hm : w ∈ matchings (L u v) 8) (j : Fin 7) :
    OneTurnStates.labR ((bip L).right (atom hm j)) = sub (ep u v w) true j := by
  funext a; cases a with
  | none => rfl
  | some a => change ((w (σ j (leaf 3 a))).2 : P) = (w (leaf 7 (WireGraph.track j a))).2; rw [σ_leaf]

/-- A sparse exceptional set for each route length suffices; no simultaneous
independence of the seven tests and no independence of their routes is assumed. -/
theorem copyL (hAB : Disjoint A B) (hL : L ≤ WireRect.lowLinks G.Adj A B s r)
    {D : ℕ} (hc : Caps L D) (hw : Wide L D)
    (Bad : Fin 7 → Finset (F L)) (hpos : 0 < Fintype.card (F L))
    (hbad : 4 * ∑ j, (Bad j).card ≤ Fintype.card (F L))
    {foot : Fin 7 → F L → Finset (↥A ⊕ ↥B)}
    (hgood : ∀ j m, m ∉ Bad j → (bip L).Robust (vx L) (vy L) (foot j)
      (WireGraph.span j + 2) 239840008 m) : Nonempty (WireGraph.L.Copy G) := by
  obtain ⟨u,v,w,hm,hg⟩ := exists_seven_good L D hc hw σ Bad hpos hbad
  let q : Ep ↪ P := ⟨ep u v w, ep_injective hAB hL hm⟩
  apply copyL_of_private q (ep_spokes hL hm)
  intro j
  have h := OneTurnStates.private_of_robust hAB hL (hgood j (atom hm j) (hg j))
  rw [left_sub, right_sub] at h
  exact h

end Erdos713.ChosenCopy
