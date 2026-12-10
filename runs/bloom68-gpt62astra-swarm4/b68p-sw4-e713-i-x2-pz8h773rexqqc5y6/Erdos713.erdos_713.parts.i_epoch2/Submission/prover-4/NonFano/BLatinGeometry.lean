import Submission.NonFano.Block
import Submission.NonFano.Pattern

/-! # Realizing a split rectangle as an ordinary graph embedding -/

namespace NonFano
open SimpleGraph Function

variable {V : Type*} {G : SimpleGraph V} (B : Block V G)

/-- Coordinate indices of the four transversals, in `linePts` order. -/
def BLatinSym : Fin 4 → Fin 3 := ![0,1,1,2]
def BLatinRow : Fin 4 → Fin 2 := ![0,0,1,1]
def BLatinCol : Fin 4 → Fin 2 := ![0,1,0,1]

private abbrev BLatinPts := Unit ⊕ Fin 3 ⊕ Fin 2 ⊕ Fin 2
private abbrev BLatinLns := Fin 3 ⊕ Fin 4

private def BLatinPt : Fin 8 → BLatinPts :=
  ![.inl (), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr (.inl 0)),
    .inr (.inr (.inl 1)), .inr (.inr (.inr 0)), .inr (.inr (.inr 1))]
private def BLatinLn : Fin 7 → BLatinLns :=
  ![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]

/-- The point labels are `O,a₀,a₁,a₂,b₀,b₁,s,t`; the line labels are
`A,B,S,w₀,w₁,w₂,w₃`. Disjointness is required even across the two label classes. -/
private theorem BLatin_embed (a : Fin 3 ↪ B.side 0) (b : Fin 2 ↪ B.side 1)
    (c : Fin 2 ↪ B.side 2) (w : Fin 4 → B.lines)
    (ha : ∀ k, B.val (w k) 0 = a (BLatinSym k))
    (hb : ∀ k, B.val (w k) 1 = b (BLatinRow k))
    (hc : ∀ k, B.val (w k) 2 = c (BLatinCol k)) : pattern ⊑ G := by
  have hw : Injective w := by
    intro i j hij
    have hr := b.injective ((hb i).symm.trans ((congrArg (B.val · 1) hij).trans (hb j)))
    have ht := c.injective ((hc i).symm.trans ((congrArg (B.val · 2) hij).trans (hc j)))
    exact (show Injective (fun k => (BLatinRow k, BLatinCol k)) by decide) (Prod.ext hr ht)
  let p : BLatinPts → V := Sum.elim (fun _ => B.root) (Sum.elim (fun i => (a i).val)
    (Sum.elim (fun i => (b i).val) (fun i => (c i).val)))
  let l : BLatinLns → V := Sum.elim B.axis (fun i => (w i).val)
  have sep {i j : Fin 3} (h : i ≠ j) (x : B.side i) (y : B.side j) : x.val ≠ y.val :=
    fun e => Finset.disjoint_left.mp (B.sides_disj i j h) x.property (e ▸ y.property)
  have rootSep {i : Fin 3} (x : B.side i) : B.root ≠ x.val := fun e => B.root_off i (e ▸ x.property)
  have axisSep (i : Fin 3) {j : Fin 3} (x : B.side j) : x.val ≠ B.axis i :=
    fun e => B.axes_off i j (e ▸ x.property)
  have lineSep {i : Fin 3} (x : B.side i) (k : Fin 4) : x.val ≠ (w k).val :=
    fun e => Finset.disjoint_left.mp (B.side_out i) x.property (e ▸ (w k).property)
  have hp : Injective p := by
    refine Sum.elim_injective.mpr ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
    · refine Sum.elim_injective.mpr ⟨Subtype.val_injective.comp a.injective, ?_, ?_⟩
      · exact Sum.elim_injective.mpr ⟨Subtype.val_injective.comp b.injective,
          Subtype.val_injective.comp c.injective, fun i j => sep (by decide) (b i) (c j)⟩
      · rintro i (j|j) <;> exact sep (by decide) _ _
    · rintro _ (j|j|j) <;> exact rootSep _
  have hl : Injective l := Sum.elim_injective.mpr ⟨B.axis_inj, Subtype.val_injective.comp hw,
    fun i k e => B.axes_out i (e ▸ (w k).property)⟩
  have hpl : ∀ i j, p i ≠ l j := by
    rintro (o|i|i|i) (j|k)
    · exact (B.root_adj j).ne
    · change B.root ≠ (w k).val
      exact fun e => B.root_out (e ▸ (w k).property)
    · exact axisSep j (a i)
    · exact lineSep (a i) k
    · exact axisSep j (b i)
    · exact lineSep (b i) k
    · exact axisSep j (c i)
    · exact lineSep (c i) k
  have aw (k) : G.Adj (a (BLatinSym k)) (w k) := ha k ▸ B.line_adj (w k) 0
  have bw (k) : G.Adj (b (BLatinRow k)) (w k) := hb k ▸ B.line_adj (w k) 1
  have cw (k) : G.Adj (c (BLatinCol k)) (w k) := hc k ▸ B.line_adj (w k) 2
  refine (pattern_contained_iff G).mpr ⟨p ∘ BLatinPt, l ∘ BLatinLn,
    Sum.elim_injective.mpr ⟨hp.comp (by decide), hl.comp (by decide), fun i j => hpl _ _⟩, ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact absurd h (by decide) | exact B.root_adj _ | exact B.side_adj _ _
          | exact aw 0 | exact aw 1 | exact aw 2 | exact aw 3
          | exact bw 0 | exact bw 1 | exact bw 2 | exact bw 3
          | exact cw 0 | exact cw 1 | exact cw 2 | exact cw 3

/-- Lift each used label back into the coordinate sort from which it was padded. -/
private theorem BLatin_lift {α β ι κ : Type*} (e : α ↪ β) (m : ι → κ) (hm : Surjective m)
    (v : ι → α) (a : κ ↪ β) (h : ∀ k, e (v k) = a (m k)) :
    ∃ f : κ ↪ α, ∀ k, v k = f (m k) := by
  have hex (i : κ) : ∃ x, e x = a i := by
    obtain ⟨k,rfl⟩ := hm i
    exact ⟨v k, h k⟩
  choose f hf using hex
  exact ⟨⟨f, fun i j hij => a.injective ((hf i).symm.trans ((congrArg e hij).trans (hf j)))⟩,
    fun k => e.injective ((h k).trans (hf (m k)).symm)⟩

/-- A split rectangle in the padded coordinates gives containment, not just a homomorphism. -/
theorem BLatin_contained {q : ℕ} (enc : ∀ i, B.side i ↪ Fin q)
    (a : Fin 3 ↪ Fin q) (b c : Fin 2 ↪ Fin q) (w : Fin 4 → B.lines)
    (ha : ∀ k, enc 0 (B.val (w k) 0) = a (BLatinSym k))
    (hb : ∀ k, enc 1 (B.val (w k) 1) = b (BLatinRow k))
    (hc : ∀ k, enc 2 (B.val (w k) 2) = c (BLatinCol k)) : pattern ⊑ G := by
  obtain ⟨a',ha'⟩ := BLatin_lift (enc 0) BLatinSym (by decide) _ a ha
  obtain ⟨b',hb'⟩ := BLatin_lift (enc 1) BLatinRow (by decide) _ b hb
  obtain ⟨c',hc'⟩ := BLatin_lift (enc 2) BLatinCol (by decide) _ c hc
  exact BLatin_embed B a' b' c' w ha' hb' hc'

end NonFano
