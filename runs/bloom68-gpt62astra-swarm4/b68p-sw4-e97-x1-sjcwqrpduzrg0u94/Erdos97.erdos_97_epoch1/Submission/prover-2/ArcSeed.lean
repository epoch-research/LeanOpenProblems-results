import Submission.ArcDefs

/-!
# A finite base of words and one-blank words

An edge chooses a full word and a slot to blank. Its color is the slot plus
the sum of the full word in `Fin 8`. At either endpoint there is an incident
edge of every color, so the two halves of the palette give four incoming
edges at each vertex. Digits encode (slot, letter) pairs.
-/

namespace Arc97
namespace SlotModel

abbrev D := Fin 8
abbrev Word := D → D
/-- A partial word: the designated slot is blank, stored canonically as zero. -/
abbrev Blank := {p : D × Word // p.2 p.1 = 0}
abbrev Vertex := Word ⊕ Blank
abbrev Edge := Word × D

private def blankAt (w : Word) (i : D) : Blank :=
  ⟨(i, Function.update w i 0), Function.update_self ..⟩

/-- The endpoints of an edge recover, respectively, its word and its slot. -/
def base : Base Vertex Edge where
  left e := Sum.inl e.1
  right e := Sum.inr (blankAt e.1 e.2)
  side := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  sideL _ := rfl
  sideR _ := rfl
  simple _ _ hl hr :=
    Prod.ext (Sum.inl.inj hl) (congrArg (fun b : Blank ↦ b.val.1) (Sum.inr.inj hr))

private def color (e : Edge) : D := e.2 + ∑ j, e.1 j

private def wordEdge (w : Word) (c : D) : Edge := (w, c - ∑ j, w j)

private theorem color_wordEdge (w : Word) (c : D) : color (wordEdge w c) = c := by
  simp [wordEdge, color]

/-- Fill the blank with the unique letter giving the requested color. -/
private def blankEdge (b : Blank) (c : D) : Edge :=
  let i := b.val.1
  let w := b.val.2
  (Function.update w i (c - i - ∑ j ∈ Finset.univ \ {i}, w j), i)

private theorem color_blankEdge (b : Blank) (c : D) : color (blankEdge b c) = c := by
  change b.val.1 + (∑ j, Function.update b.val.2 b.val.1 _ j) = c
  rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
  abel

private theorem right_blankEdge (b : Blank) (c : D) : base.right (blankEdge b c) = Sum.inr b := by
  rcases b with ⟨⟨i, w⟩, hw⟩
  apply congrArg Sum.inr
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · change Function.update (Function.update w i _) i 0 = w
    rw [Function.update_idem, ← show w i = 0 from hw, Function.update_eq_self]

private def orientation (e : Edge) : Bool := decide (4 ≤ (color e).val)

/-- Colors 0–3 enter the full-word side; colors 4–7 enter the blank side. -/
def seed : Seed base where
  mark := Sum.inl (fun _ ↦ 0)
  ori := orientation
  incoming := by
    rintro (w | b)
    · refine ⟨fun k ↦ wordEdge w (k.castAdd 4), ?_, ?_⟩
      · intro k l h
        exact Fin.castAdd_injective 4 4 (by simpa only [color_wordEdge] using congrArg color h)
      · intro k
        have ho : orientation (wordEdge w (k.castAdd 4)) = false := by
          simp [orientation, color_wordEdge, Nat.not_le.mpr k.isLt]
        rw [Base.head, ho]
        rfl
    · refine ⟨fun k ↦ blankEdge b (Fin.natAdd 4 k), ?_, ?_⟩
      · intro k l h
        exact Fin.natAdd_injective 4 4 (by simpa only [color_blankEdge] using congrArg color h)
      · intro k
        have ho : orientation (blankEdge b (Fin.natAdd 4 k)) = true := by
          simp [orientation, color_blankEdge]
        rw [Base.head, ho]
        exact right_blankEdge _ _

/-- Code the slot as well as the letter: distinct pairs give distinct naturals. -/
private def digit (i a : D) : ℕ := (finProdFinEquiv (i, a)).val

private theorem digit_inj {i j a b : D} (h : digit i a = digit j b) : i = j ∧ a = b :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h) : (i, a) = (j, b))

private def digitsOn (w : Word) (s : Finset D) : Finset ℕ := s.image fun i ↦ digit i (w i)

private theorem digit_mem {i a : D} {w : Word} {s : Finset D} :
    digit i a ∈ digitsOn w s ↔ i ∈ s ∧ a = w i := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, ha⟩ := digit_inj he
    exact ⟨hj, ha.symm⟩
  · rintro ⟨hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

/-- An equal label must contain every occupied slot with the same letter. -/
private theorem read_digit {w u : Word} {s t : Finset D} (h : digitsOn w s = digitsOn u t)
    {i : D} (hi : i ∈ s) : i ∈ t ∧ w i = u i := by
  have hm : digit i (w i) ∈ digitsOn w s := digit_mem.mpr ⟨hi, rfl⟩
  exact digit_mem.mp (h ▸ hm)

private def label : Vertex → Finset ℕ
  | .inl w => digitsOn w Finset.univ
  | .inr b => digitsOn b.val.2 (Finset.univ.erase b.val.1)

private theorem blank_separated (b d : Blank) (h : label (.inr b) = label (.inr d)) : b = d := by
  rcases b with ⟨⟨i, w⟩, hw⟩
  rcases d with ⟨⟨j, u⟩, hu⟩
  change digitsOn w (Finset.univ.erase i) = digitsOn u (Finset.univ.erase j) at h
  have hij : i = j := by
    by_contra hne
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    exact Finset.notMem_erase i _ (read_digit h.symm hi).1
  subst j
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · funext k
    by_cases hk : k = i
    · subst k
      exact hw.trans hu.symm
    · exact (read_digit h (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)).2

private theorem label_blankAt (w : Word) (i : D) :
    label (.inr (blankAt w i)) = digitsOn w (Finset.univ.erase i) := by
  apply Finset.image_congr
  intro j hj
  change digit j (Function.update w i 0 j) = digit j (w j)
  rw [Function.update_of_ne (show j ≠ i from Finset.ne_of_mem_erase hj)]

/-- Labels record all occupied slots; blanking deletes just the chosen digit. -/
def digits : Digits base where
  label := label
  sep := by
    rintro (w | b) (u | d) hs h
    · apply congrArg Sum.inl
      funext i
      exact (read_digit (show digitsOn w Finset.univ = digitsOn u Finset.univ from h)
        (Finset.mem_univ i)).2
    · cases hs
    · cases hs
    · exact congrArg Sum.inr (blank_separated b d h)
  cover := by
    rintro ⟨w, i⟩
    refine ⟨digit i (w i), ?_⟩
    change digit i (w i) ∉ label (.inr (blankAt w i)) ∧
      digitsOn w Finset.univ = insert _ (label (.inr (blankAt w i)))
    rw [label_blankAt]
    constructor
    · simp [digit_mem]
    · simpa only [digitsOn, Finset.image_insert] using
        congrArg (digitsOn w) (Finset.insert_erase (Finset.mem_univ i)).symm

end SlotModel

/-- A finite simple base with a four-incoming orientation and one-digit covers. -/
theorem baseExists :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Base V E),
      Nonempty (Seed G) ∧ Nonempty (Digits G) :=
  ⟨SlotModel.Vertex, SlotModel.Edge, inferInstance, inferInstance, SlotModel.base,
    ⟨SlotModel.seed⟩, ⟨SlotModel.digits⟩⟩

end Arc97
