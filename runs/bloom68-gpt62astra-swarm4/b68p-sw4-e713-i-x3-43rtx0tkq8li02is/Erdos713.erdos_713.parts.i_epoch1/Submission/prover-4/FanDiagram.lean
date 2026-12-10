import Submission.FanDiagramDefs
import Submission.FanDiagramAux
import Submission.LatinFrame

/-! # Extending an ordinary split `H0` copy by two auxiliary fan columns

`Macro.diagram_extends_copy` even records the agreement on all 15 original
labels. `diagram_of_copy` exports the result in the lift's role ordering.
Goodness is tested in the ambient quotient, not in its isolated subgraph.
-/

namespace Erdos713.Fan

open Finset SimpleGraph

/-- The six true lines, in the actual `Geom.H0` order. Its last two lines
are reserved for the split joins `wB` and `wC`. -/
def hLine : Line → Fin 8
  | .uvw => 0 | .uab => 1 | .ucd => 2 | .vac => 3 | .vbd => 4 | .wad => 5

namespace Macro

/-- Interpret each original `H0` vertex as its role in the enlarged diagram. -/
def coreRole : Fin 7 ⊕ Fin 8 → Bundle ⊕ MacroLine := Sum.elim
  ![.inl (.inl .u), .inl (.inl .v), .inl (.inr .w), .inl (.inl .a),
    .inl (.inl .b), .inl (.inl .c), .inl (.inl .d)]
  ![.inr (.inl .uvw), .inr (.inl .uab), .inr (.inl .ucd), .inr (.inl .vac),
    .inr (.inl .vbd), .inr (.inl .wad), .inr (guardLine ⟨(.b,.w),rfl⟩),
    .inr (guardLine ⟨(.c,.w),rfl⟩)]

private abbrev Core := Fin 7 ⊕ Fin 8
private abbrev Blocks := (Core ⊕ Option Row) ⊕ Option Row

private def wIndex (r : Row) : Fin 8 := if r = .u then 0 else if r = .b then 6 else 7

/-- Reorder the requested roles into the core, first fresh star, second fresh star. -/
private def slot : Bundle ⊕ MacroLine → Blocks
  | .inl (.inl r) => .inl (.inl (.inl (hRow r)))
  | .inl (.inr .w) => .inl (.inl (.inl 2))
  | .inl (.inr .z₁) => .inl (.inr none)
  | .inl (.inr .z₂) => .inr none
  | .inr (.inl l) => .inl (.inl (.inr (hLine l)))
  | .inr (.inr g) => match colOf g.1 with
    | .w => .inl (.inl (.inr (wIndex (rowOf g.1))))
    | .z₁ => .inl (.inr (some (rowOf g.1)))
    | .z₂ => .inr (some (rowOf g.1))

private theorem slot_inj : Function.Injective slot := by decide
private theorem slot_core : ∀ a, slot (coreRole a) = .inl (.inl a) := by decide

private theorem slot_guard : ∀ g, slot (.inr (guardLine g)) = match colOf g with
    | .w => .inl (.inl (.inr (wIndex (rowOf g))))
    | .z₁ => .inl (.inr (some (rowOf g)))
    | .z₂ => .inr (some (rowOf g)) := by decide

private theorem row_true : ∀ r l, rowInc r l = true →
    Geom.H0.Adj (.inl (hRow r)) (.inr (hLine l)) := by decide
private theorem w_true : ∀ l, hasW l = true → Geom.H0.Adj (.inl 2) (.inr (hLine l)) := by decide
private theorem row_split : ∀ g, colOf g = .w →
    Geom.H0.Adj (.inl (hRow (rowOf g))) (.inr (wIndex (rowOf g))) := by decide
private theorem w_split : ∀ g, colOf g = .w →
    Geom.H0.Adj (.inl 2) (.inr (wIndex (rowOf g))) := by decide

/-- Concatenate two injections with disjoint ranges, still in one vertex type. -/
private def appendEmb {A B I : Type*} [Fintype A] (e : A ↪ I) (j : B ↪ I)
    (fresh : ∀ b, j b ∉ univ.map e) : (A ⊕ B) ↪ I where
  toFun := Sum.elim e j
  inj' := e.injective.sumElim j.injective fun a b he =>
    fresh b (he ▸ mem_map_of_mem e (mem_univ a))

variable {I : Type*} [Fintype I] [DecidableEq I] (Q : SimpleGraph I) [DecidableRel Q.Adj]

/-- Keep the 15 labels of the given ordinary copy. Add two labels and twelve
pairwise different joins, with no cross-role collisions. -/
theorem diagram_extends_copy (f : Geom.H0.Copy Q) {k : ℕ} (hk : 10000 ≤ k)
    (hn : k^2 ≤ 2 * Fintype.card I) (hd : ∀ x, Q.degree x ≤ 2*k)
    (hm : ∀ r, (unjoined Q (f (.inl (hRow r)))).card ≤ Fintype.card I / 1000)
    (hc : ∀ r s, r ≠ s → Moore.codeg Q (f (.inl (hRow r))) (f (.inl (hRow s))) ≤ k / 1000) :
    ∃ D : Diagram Q, ∀ a, D.lab (coreRole a) = f a := by
  let P (r : Row) := f (.inl (hRow r))
  let core := f.toEmbedding
  obtain ⟨A⟩ := exists_aux_star Q P (univ.map core) hk hn hd hm hc
    (fun r => mem_map_of_mem core (mem_univ (.inl (hRow r) : Core))) (by simp)
  let e₁ := appendEmb core A.lab A.fresh
  obtain ⟨B⟩ := exists_aux_star Q P (univ.map e₁) hk hn hd hm hc
    (fun r => mem_map_of_mem e₁ (mem_univ (.inl (.inl (hRow r)) : Core ⊕ Option Row))) (by simp; decide)
  let e := appendEmb e₁ B.lab B.fresh
  let lab := (⟨slot,slot_inj⟩ : (Bundle ⊕ MacroLine) ↪ Blocks).trans e
  refine ⟨⟨lab, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun r l hr => f.toHom.map_adj (row_true r l hr)
  · exact fun l hl => f.toHom.map_adj (w_true l hl)
  · intro g
    change Q.Adj (P (rowOf g)) (e (slot (.inr (guardLine g))))
    rw [slot_guard]
    cases hg : colOf g with
    | w => exact f.toHom.map_adj (row_split g hg)
    | z₁ => exact A.row_adj _
    | z₂ => exact B.row_adj _
  · intro g
    change Q.Adj (e (slot (.inl (.inr (colOf g))))) (e (slot (.inr (guardLine g))))
    rw [slot_guard]
    cases hg : colOf g with
    | w => exact f.toHom.map_adj (w_split g hg)
    | z₁ => exact A.aux_adj _
    | z₂ => exact B.aux_adj _
  · intro a
    change e (slot (coreRole a)) = f a
    rw [slot_core]; rfl

/-- Sum-indexed diagram for consumers using the private-guard role presentation. -/
theorem diagram_of_copy (f : Geom.H0.Copy Q) {k : ℕ} (hk : 10000 ≤ k)
    (hn : k^2 ≤ 2 * Fintype.card I) (hd : ∀ x, Q.degree x ≤ 2*k)
    (hm : ∀ r, (unjoined Q (f (.inl (hRow r)))).card ≤ Fintype.card I / 1000)
    (hc : ∀ r s, r ≠ s → Moore.codeg Q (f (.inl (hRow r))) (f (.inl (hRow s))) ≤ k / 1000) :
    Nonempty (Diagram Q) := by
  obtain ⟨D,_⟩ := diagram_extends_copy Q f hk hn hd hm hc
  exact ⟨D⟩

end Macro

variable {I : Type*} [Fintype I] [DecidableEq I] (Q : SimpleGraph I) [DecidableRel Q.Adj]

/-- Entry point in the role presentation of `FanLiftDefs`. -/
theorem diagram_of_copy (f : Geom.H0.Copy Q) {k : ℕ} (hk : 10000 ≤ k)
    (hn : k^2 ≤ 2 * Fintype.card I) (hd : ∀ x, Q.degree x ≤ 2*k)
    (hm : ∀ r, (unjoined Q (f (.inl (hRow r)))).card ≤ Fintype.card I / 1000)
    (hc : ∀ r s, r ≠ s → Moore.codeg Q (f (.inl (hRow r))) (f (.inl (hRow s))) ≤ k / 1000) :
    Nonempty (Diagram Q) := (Macro.diagram_of_copy Q f hk hn hd hm hc).map Macro.Diagram.toLift

/-- The `Moore.misses` bound (counting nonunique joins as well as missing ones)
is stronger than the missing-partner bound used in the construction. -/
theorem diagram_of_copy_misses (f : Geom.H0.Copy Q) {k : ℕ} (hk : 10000 ≤ k)
    (hn : k^2 ≤ 2 * Fintype.card I) (hd : ∀ x, Q.degree x ≤ 2*k)
    (hm : ∀ r, (Moore.misses Q (f (.inl (hRow r)))).card ≤ Fintype.card I / 1000)
    (hc : ∀ r s, r ≠ s → Moore.codeg Q (f (.inl (hRow r))) (f (.inl (hRow s))) ≤ k / 1000) :
    Nonempty (Diagram Q) := diagram_of_copy Q f hk hn hd
      (fun r => (card_le_card (unjoined_subset_misses Q _)).trans (hm r)) hc

/-- When bad vertices have been isolated in `Q'`, every row of an `H0` copy
there is good. Use those rows in `Q`, not in the isolated graph, to find the
auxiliaries. No density assumptions on the auxiliaries themselves are needed. -/
theorem diagram_of_good_subcopy {Q' : SimpleGraph I} (hle : Q' ≤ Q) (f : Geom.H0.Copy Q')
    {k : ℕ} (hk : 10000 ≤ k) (hn : k^2 ≤ 2 * Fintype.card I) (hd : ∀ x, Q.degree x ≤ 2*k)
    (Good : I → Prop) (ha : ∀ {x y}, Q'.Adj x y → Good x)
    (hm : ∀ x, Good x → (unjoined Q x).card ≤ Fintype.card I / 1000)
    (hc : ∀ x y, Good x → Good y → x ≠ y → Moore.codeg Q x y ≤ k / 1000) :
    Nonempty (Diagram Q) := by
  have rowEdge : ∀ r, ∃ j : Fin 8, Geom.H0.Adj (.inl (hRow r)) (.inr j) := by decide
  have hg (r : Row) : Good (f (.inl (hRow r))) := by
    obtain ⟨j,hj⟩ := rowEdge r
    exact ha (f.toHom.map_adj hj)
  let F := (Copy.ofLE Q' Q hle).comp f
  apply diagram_of_copy Q F hk hn hd (fun r => hm _ (hg r))
  intro r s hrs
  exact hc _ _ (hg r) (hg s) fun he => hrs (hRow_injective (Sum.inl.inj (f.injective he)))

end Erdos713.Fan
