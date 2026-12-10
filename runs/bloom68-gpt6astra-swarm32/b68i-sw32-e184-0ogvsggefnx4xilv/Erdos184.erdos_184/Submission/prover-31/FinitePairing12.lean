import FormalConjecturesUtil

/-!
# Pairing an arbitrary finite set

`Pairing s` partitions a finset into two-element sets and a remainder of cardinality
`s.card % 2`. Its endpoint map is injective on *all* pair/endpoint positions, so an
element is consumed by at most one pair. No finiteness assumption on the ambient
type, graph structure, or additional ownership data is used.

`choosePairing` enumerates the finite subtype of `s`, uses positions `2 * i + b`,
and takes the complement of these endpoints as its remainder.
-/

universe u

namespace FinitePairing12

variable {V : Type u}

/-- Disjoint pairs covering `s`, with exactly its parity remainder left over. -/
structure Pairing (s : Finset V) where
  ends : Fin (s.card / 2) → Fin 2 → V
  ends_mem : ∀ i b, ends i b ∈ s
  ends_injective : Function.Injective
    (fun x : Fin (s.card / 2) × Fin 2 => ends x.1 x.2)
  rest : Finset V
  rest_subset : rest ⊆ s
  rest_card : rest.card = s.card % 2
  disjoint_rest : ∀ i b, ends i b ∉ rest
  covered : ∀ v ∈ s, v ∈ rest ∨ ∃ i b, ends i b = v

namespace Pairing

variable {s : Finset V} (p : Pairing s)

/-- The first endpoint of a pair. -/
abbrev left (i : Fin (s.card / 2)) : V := p.ends i 0

/-- The second endpoint of a pair. -/
abbrev right (i : Fin (s.card / 2)) : V := p.ends i 1

/-- Equality of endpoints determines both their pair and their position. -/
@[simp] theorem ends_eq_iff {i j : Fin (s.card / 2)} {b c : Fin 2} :
    p.ends i b = p.ends j c ↔ i = j ∧ b = c := by
  constructor
  · intro h
    have h' : (i, b) = (j, c) := p.ends_injective h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The two endpoints of each pair are distinct. -/
theorem ends_ne (i : Fin (s.card / 2)) : p.ends i 0 ≠ p.ends i 1 := by
  intro h
  have h01 : (0 : Fin 2) = 1 := (p.ends_eq_iff.mp h).2
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- There is at most one unpaired element. -/
theorem rest_card_le_one : p.rest.card ≤ 1 := by
  rw [p.rest_card]
  omega

/-- The remainder is empty exactly when the set has even cardinality. -/
@[simp] theorem rest_eq_empty_iff : p.rest = ∅ ↔ s.card % 2 = 0 := by
  rw [← Finset.card_eq_zero, p.rest_card]

/-- Exact coverage, including the converse provided by membership and subset fields. -/
theorem mem_iff_rest_or_ends {v : V} :
    v ∈ s ↔ v ∈ p.rest ∨ ∃ i b, p.ends i b = v := by
  constructor
  · exact p.covered v
  · rintro (hv | ⟨i, b, rfl⟩)
    · exact p.rest_subset hv
    · exact p.ends_mem i b

variable [DecidableEq V]

/-- The two-element finset represented by a pair index. -/
def pair2 (i : Fin (s.card / 2)) : Finset V := {p.left i, p.right i}

@[simp] theorem mem_pair2 {i : Fin (s.card / 2)} {v : V} :
    v ∈ p.pair2 i ↔ v = p.ends i 0 ∨ v = p.ends i 1 := by
  simp [pair2, left, right]

/-- Every represented pair has exactly two elements. -/
@[simp] theorem pair2_card (i : Fin (s.card / 2)) : (p.pair2 i).card = 2 :=
  Finset.card_pair (p.ends_ne i)

theorem pair2_subset (i : Fin (s.card / 2)) : p.pair2 i ⊆ s := by
  intro v hv
  rcases p.mem_pair2.mp hv with rfl | rfl <;> exact p.ends_mem _ _

/-- An element cannot occur in two different pairs. -/
theorem index_eq_of_mem_pair2 {i j : Fin (s.card / 2)} {v : V}
    (hi : v ∈ p.pair2 i) (hj : v ∈ p.pair2 j) : i = j := by
  rcases p.mem_pair2.mp hi with hi | hi <;>
    rcases p.mem_pair2.mp hj with hj | hj <;>
    exact (p.ends_eq_iff.mp (hi.symm.trans hj)).1

theorem pair2_disjoint {i j : Fin (s.card / 2)} (hij : i ≠ j) :
    Disjoint (p.pair2 i) (p.pair2 j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact hij (p.index_eq_of_mem_pair2 hi hj)

theorem pair2_disjoint_rest (i : Fin (s.card / 2)) :
    Disjoint (p.pair2 i) p.rest := by
  apply Finset.disjoint_left.mpr
  intro v hv
  rcases p.mem_pair2.mp hv with rfl | rfl <;> exact p.disjoint_rest _ _

/-- Exact coverage by the remainder and the represented two-element finsets. -/
theorem mem_iff_rest_or_pair2 {v : V} :
    v ∈ s ↔ v ∈ p.rest ∨ ∃ i, v ∈ p.pair2 i := by
  constructor
  · intro hv
    rcases p.covered v hv with hr | ⟨i, b, hb⟩
    · exact Or.inl hr
    · right
      refine ⟨i, ?_⟩
      apply p.mem_pair2.mpr
      fin_cases b
      · exact Or.inl hb.symm
      · exact Or.inr hb.symm
  · rintro (hr | ⟨i, hi⟩)
    · exact p.rest_subset hr
    · exact p.pair2_subset i hi

/-- Counting occurrences by pair index never counts an element more than once. -/
theorem count_occurrences_le_one (v : V) :
    (Finset.univ.filter (fun i : Fin (s.card / 2) =>
      v = p.ends i 0 ∨ v = p.ends i 1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact p.index_eq_of_mem_pair2
    (p.mem_pair2.mpr (Finset.mem_filter.mp hi).2)
    (p.mem_pair2.mpr (Finset.mem_filter.mp hj).2)

end Pairing

variable [DecidableEq V]

/-- Choose a pairing of any finset, without a `Fintype` instance on its ambient type. -/
noncomputable def choosePairing (s : Finset V) : Pairing s := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  let pos : Fin (s.card / 2) × Fin 2 → Fin s.card := fun x =>
    ⟨2 * x.1.val + x.2.val, by
      have hi := x.1.isLt
      have hb := x.2.isLt
      omega⟩
  have hpos : Function.Injective pos := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hval : 2 * i.val + b.val = 2 * j.val + c.val := congrArg Fin.val h
    have hb := b.isLt
    have hc := c.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  let ends : Fin (s.card / 2) → Fin 2 → V := fun i b => (e (pos (i, b))).val
  have hends : Function.Injective
      (fun x : Fin (s.card / 2) × Fin 2 => ends x.1 x.2) := by
    intro x y h
    apply hpos
    apply e.injective
    exact Subtype.ext h
  let used : Finset V := Finset.univ.image
    (fun x : Fin (s.card / 2) × Fin 2 => ends x.1 x.2)
  have hused : used ⊆ s := by
    intro v hv
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hv
    exact (e (pos (i, b))).property
  have hcard : used.card = s.card / 2 * 2 := by
    dsimp [used]
    rw [Finset.card_image_of_injective _ hends]
    simp
  refine {
    ends := ends
    ends_mem := fun i b => (e (pos (i, b))).property
    ends_injective := hends
    rest := s \ used
    rest_subset := Finset.sdiff_subset
    rest_card := ?_
    disjoint_rest := ?_
    covered := ?_
  }
  · rw [Finset.card_sdiff_of_subset hused, hcard]
    omega
  · intro i b h
    exact (Finset.mem_sdiff.mp h).2
      (Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩)
  · intro v hv
    by_cases hu : v ∈ used
    · right
      obtain ⟨⟨i, b⟩, _, heq⟩ := Finset.mem_image.mp hu
      exact ⟨i, b, heq⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hu⟩)

end FinitePairing12
