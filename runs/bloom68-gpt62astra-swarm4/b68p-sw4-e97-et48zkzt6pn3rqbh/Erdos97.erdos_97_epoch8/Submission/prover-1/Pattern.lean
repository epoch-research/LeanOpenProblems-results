import Submission.Core
import Submission.ChampionPalette

/-! # A finite three-layer pattern from the champion palette

The A rows use seven-label transversals. A support for a B or C row must also
keep its palette after deleting any label outside the palette. On A and C rows
we mark one palette label to skip; a B row has no mark.
-/

namespace E97

noncomputable section

open Finset Erdos97.ChampionPalette

namespace PatternConstruction

set_option maxRecDepth 4096

private def Seven (V : Finset Label) : Prop := V.card = 7 ∧ Transversal V

private def Eight (U : Finset Label) : Prop :=
  U.card = 8 ∧ Transversal U ∧ ∀ i ∈ U \ palette U, palette (U.erase i) = palette U

private lemma seven_palette {V : Finset Label} (h : Seven V) : (palette V).card = 4 :=
  palette_card (by rw [h.1]; decide)

private lemma eight_palette {U : Finset Label} (h : Eight U) : (palette U).card = 4 :=
  palette_card (by rw [h.1]; decide)

/-- Coherence on intermediate supports makes every champion extension an Eight support. -/
private lemma extend {V Q : Finset Label} (hV : Seven V) (hQV : Q ⊆ V) (hc : Q.card = 3) :
    ∃ f : Fin 4 ↪ Label, ∀ t, f t ∉ V ∧ Eight (insert (f t) V) ∧
      palette (insert (f t) V) = insert (f t) Q := by
  obtain ⟨f, hf⟩ := four_extensions V Q hV.2 (by rw [hV.1]) hQV hc
  refine ⟨f, fun t => ?_⟩
  obtain ⟨_, fresh, htr, hpal⟩ := hf t
  have whole := hpal V Subset.rfl hQV
  refine ⟨fresh, ⟨?_, htr, ?_⟩, whole⟩
  · rw [card_insert_of_notMem fresh, hV.1]
  · intro i hi
    rw [whole] at hi ⊢
    have hout := (mem_sdiff.mp hi).2
    have hne : f t ≠ i := fun he => hout (he ▸ mem_insert_self _ _)
    rw [erase_insert_of_ne hne]
    exact hpal (V.erase i) (erase_subset _ _) (subset_erase.mpr
      ⟨hQV, fun h => hout (mem_insert_of_mem h)⟩)

private lemma peel {U : Finset Label} (hU : Eight U) {i : Label} (hi : i ∈ U \ palette U) :
    Seven (U.erase i) ∧ palette (U.erase i) = palette U :=
  ⟨⟨by rw [card_erase_of_mem (mem_sdiff.mp hi).1, hU.1],
    hU.2.1.mono (erase_subset _ _)⟩, hU.2.2 i hi⟩

private abbrev Marked (P : Finset Label → Prop) :=
  {p : Finset Label × Label // P p.1 ∧ p.2 ∈ palette p.1}

private abbrev Bare := {U : Finset Label // Eight U}

private instance (P : Finset Label → Prop) : Fintype (Marked P) := Fintype.ofFinite _
private instance : Fintype Bare := Fintype.ofFinite _

private inductive Node where
  | a (p : Marked Seven)
  | b (p : Bare)
  | c (p : Marked Eight)
  deriving Fintype

private def markedFull {P : Finset Label → Prop} (p : Marked P) := (palette p.1.1).erase p.1.2

private lemma marked_subset {P : Finset Label → Prop} (p : Marked P) : markedFull p ⊆ p.1.1 :=
  (erase_subset _ _).trans (palette_subset _)

private lemma marked_card {P : Finset Label → Prop} (p : Marked P) (h : (palette p.1.1).card = 4) :
    (markedFull p).card = 3 := by
  rw [markedFull, card_erase_of_mem p.2.2, h]

/-- One representative for each role, used to give a starting transversal. -/
private def rep (r : Role) : Label := by
  let R := (univ : Finset Role).erase r
  have h : 3 ≤ R.card := by simp [R, Role]
  exact ⟨r, ⟨∅, mem_powerset.mpr (empty_subset _)⟩,
    ⟨(exists_subset_card_eq h).choose, mem_powersetCard.mpr (exists_subset_card_eq h).choose_spec⟩, 0⟩

private lemma role_rep (r : Role) : role (rep r) = r := rfl

private theorem node_nonempty : Nonempty Node := by
  let R := (univ : Finset Role).erase 0
  let V := R.image rep
  have hV : Seven V := by
    constructor
    · rw [show V = R.image rep from rfl, card_image_of_injective _ (Function.LeftInverse.injective role_rep)]
      simp [R, Role]
    · intro a ha b hb hab
      obtain ⟨r, _, rfl⟩ := mem_image.mp ha
      obtain ⟨s, _, rfl⟩ := mem_image.mp hb
      exact congrArg rep hab
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (palette V).card by rw [seven_palette hV]; decide)
  exact ⟨.a ⟨(V, j), hV, hj⟩⟩

private def layer : Node → Layer
  | .a _ => .a
  | .b _ => .b
  | .c _ => .c

private def support : Node → Finset Label
  | .a p => p.1.1
  | .b p => p.1
  | .c p => p.1.1

private def full : Node → Finset Label
  | .a p => markedFull p
  | .b p => palette p.1
  | .c p => markedFull p

private def skip : Node → Label
  | .a p => p.1.2
  | .b _ => rep 0 -- B is unique on its support, so has no peers.
  | .c p => p.1.2

private lemma marked_peers {P : Finset Label → Prop} (p q : Marked P)
    (h : p.1.1 = q.1.1) (hne : q ≠ p) :
    p.1.2 ∉ markedFull p ∧ q.1.2 ∉ markedFull q ∧ p.1.2 ≠ q.1.2 ∧
      insert p.1.2 (markedFull p) = insert q.1.2 (markedFull q) := by
  refine ⟨notMem_erase _ _, notMem_erase _ _, ?_, ?_⟩
  · exact fun he => hne (Subtype.ext (Prod.ext h.symm he.symm))
  · exact (insert_erase p.2.2).trans ((congrArg palette h).trans (insert_erase q.2.2).symm)

private lemma fourIn {S : Finset Label} (hc : S.card = 4) :
    ∃ f : Fin 4 ↪ Label, ∀ t, f t ∈ S := by
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4) (s := S) (by simp [hc])
  exact ⟨f, fun t => hf (Set.mem_range_self t)⟩

private def design : Pattern Label Node where
  layer := layer
  U := support
  F := full
  subset p := by
    cases p with
    | a p => exact marked_subset p
    | b p => exact palette_subset p.1
    | c p => exact marked_subset p
  sizeU p := by
    cases p with
    | a p => exact p.2.1.1
    | b p => exact p.2.1
    | c p => exact p.2.1.1
  sizeF p := by
    cases p with
    | a p => exact marked_card p (seven_palette p.2.1)
    | b p => exact eight_palette p.2
    | c p => exact marked_card p (eight_palette p.2.1)
  skipLabel := skip
  peers p q hl hU hne := by
    cases p <;> cases q <;> cases hl
    · exact marked_peers _ _ hU fun he => hne (congrArg Node.a he)
    · exact (hne (congrArg Node.b (Subtype.ext hU.symm))).elim
    · exact marked_peers _ _ hU fun he => hne (congrArg Node.c he)
  successors p := by
    cases p with
    | a p =>
      -- Add one of four fresh champions to the occupied set and to the full set.
      obtain ⟨f, hf⟩ := extend p.2.1 (marked_subset p) (marked_card p (seven_palette p.2.1))
      let b (t : Fin 4) : Node := .b ⟨insert (f t) p.1.1, (hf t).2.1⟩
      refine ⟨⟨b, ?_⟩, fun t => ⟨f t, rfl, (hf t).1, rfl, (hf t).2.2⟩⟩
      intro s t he
      exact f.injective ((insert_inj (hf s).1).mp (congrArg support he))
    | b p =>
      -- Skip one of the four palette labels without changing the support.
      obtain ⟨f, hf⟩ := fourIn (eight_palette p.2)
      let c (t : Fin 4) : Node := .c ⟨(p.1, f t), p.2, hf t⟩
      exact ⟨⟨c, fun _ _ he => f.injective (congrArg skip he)⟩,
        fun t => ⟨f t, rfl, hf t, rfl, rfl⟩⟩
    | c p =>
      -- Delete a label outside the *whole* palette. Both palette and skip persist.
      let U := p.1.1
      have hU : Eight U := p.2.1
      have hc : (U \ palette U).card = 4 := by
        rw [card_sdiff_of_subset (palette_subset U), eight_palette hU, hU.1]
      obtain ⟨f, hf⟩ := fourIn hc
      have ha (t : Fin 4) := peel hU (hf t)
      let a (t : Fin 4) : Node := .a ⟨(U.erase (f t), p.1.2), (ha t).1, by
        change p.1.2 ∈ palette (U.erase (f t))
        rw [(ha t).2]
        exact p.2.2⟩
      refine ⟨⟨a, ?_⟩, fun t => ⟨f t, rfl, ?_, rfl, ?_⟩⟩
      · intro s t he
        exact f.injective ((erase_inj U (mem_sdiff.mp (hf s)).1).mp (congrArg support he))
      · exact sdiff_subset_sdiff_right U (erase_subset _ _) (hf t)
      · exact congrArg (fun W : Finset Label => W.erase p.1.2) (ha t).2

end PatternConstruction

open PatternConstruction in
/-- A nonempty finite three-layer pattern with four distinct successors per state. -/
theorem exists_pattern : ∃ (ι σ : Type) (_ : Fintype ι) (_ : Fintype σ) (_ : Nonempty σ)
    (d : DecidableEq ι), Nonempty (@Pattern ι σ d) :=
  ⟨Label, Node, inferInstance, inferInstance, node_nonempty, inferInstance, ⟨design⟩⟩

end
end E97
