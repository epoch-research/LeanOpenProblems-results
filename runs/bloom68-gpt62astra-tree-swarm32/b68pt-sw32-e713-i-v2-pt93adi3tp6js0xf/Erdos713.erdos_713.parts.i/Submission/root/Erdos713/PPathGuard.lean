import Submission.Erdos713.PPath

/-! # Deterministic extension of a guarded equality path -/

namespace E713.PPath

open Finset

variable {V W : Type*} {k : ℕ}

theorem locals_eq_node (r : Trace k V) (i : Fin k) (c : Pattern.Cell) :
    locals r (i,c) = node (r i) c := by
  cases c with
  | value | center => rfl
  | wing s => cases s <;> rfl

@[simp] theorem locals_snoc_cast (r : Trace k V) (g : V × (V × V × V))
    (i : Fin k) (c : Pattern.Cell) : locals (Fin.snoc r g) (i.castSucc,c) = locals r (i,c) := by
  simp only [locals_eq_node, Fin.snoc_castSucc]

@[simp] theorem locals_snoc_last (r : Trace k V) (g : V × (V × V × V))
    (c : Pattern.Cell) : locals (Fin.snoc r g) (Fin.last k,c) = node g c := by
  simp only [locals_eq_node, Fin.snoc_last]

@[simp] theorem last_snoc (a : V) (r : Trace k V) (g : V × (V × V × V)) :
    last a (Fin.snoc r g) = g.1 := by
  change Fin.cons (α := fun _ ↦ V) a (fun j ↦ (Fin.snoc (α := fun _ ↦ V × (V × V × V)) r g j).1) (Fin.last k).succ = g.1
  simp

theorem locals_mem_coreSet [DecidableEq V] (r : Trace k V) (i : Fin k × Pattern.Cell) :
    locals r i ∈ coreSet r := mem_image_of_mem _ (mem_univ i)

theorem mr_subset_markSet [DecidableEq W] (marks : V → V → Finset W) (r : Trace k V) (i : Fin k) :
    mr marks (r i) ⊆ markSet marks r := fun _ hw ↦ mem_biUnion.mpr ⟨i,mem_univ _,hw⟩

@[simp] theorem markSet_snoc [DecidableEq W] (marks : V → V → Finset W) (r : Trace k V)
    (g : V × (V × V × V)) : markSet marks (Fin.snoc r g) = markSet marks r ∪ mr marks g := by
  ext w
  simp only [markSet, mem_biUnion, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.lastCases with
    | last => exact Or.inr (by simpa using hi)
    | cast j => exact Or.inl ⟨j,by simpa using hi⟩
  · rintro (⟨i,h⟩ | h)
    · exact ⟨i.castSucc, by simpa using h⟩
    · exact ⟨Fin.last k, by simpa using h⟩

theorem guard_zero [DecidableEq W] (marks : V → V → Finset W) (near : W → Finset V)
    (a : V) (r : Trace 0 V) : Guard marks near a r := by
  refine ⟨fun i ↦ Fin.elim0 i.1, fun i ↦ Fin.elim0 i.1, fun i ↦ i.elim0, ?_⟩
  intro w hw
  obtain ⟨i,hi,-⟩ := mem_biUnion.mp hw
  exact i.elim0

/-- All earlier labels and marks remain safe on adjoining a fresh, separated gate. -/
theorem guard_snoc [DecidableEq V] [DecidableEq W] {marks : V → V → Finset W}
    {near : W → Finset V} {a : V} {r : Trace k V} {g : V × (V × V × V)}
    (h : Guard marks near a r) (hi : Function.Injective (node g))
    (hf : ∀ c, node g c ∉ insert a (coreSet r)) (hd : Disjoint (markSet marks r) (mr marks g))
    (ho : ∀ w ∈ markSet marks r, g.1 ∉ near w) (hn : ∀ w ∈ mr marks g, g.1 ∉ near w) :
    Guard marks near a (Fin.snoc r g) := by
  have cross (c : Pattern.Cell) (i : Fin k × Pattern.Cell) : node g c ≠ locals r i := by
    intro he
    exact hf c (mem_insert_of_mem (he ▸ locals_mem_coreSet r i))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i,c⟩ ⟨j,d⟩ he
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact Prod.ext rfl (hi (by simpa using he))
      | cast j => exact ((cross c (j,d)) (by simpa using he)).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact ((cross d (i,c)) (by simpa using he.symm)).elim
      | cast j =>
        exact congrArg (fun p : Fin k × Pattern.Cell ↦ (p.1.castSucc,p.2)) (h.inj (by simpa using he))
  · rintro ⟨i,c⟩
    cases i using Fin.lastCases with
    | last => exact fun he ↦ hf c (mem_insert.mpr (.inl (by simpa using he)))
    | cast j => simpa using h.fresh (j,c)
  · intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j => simpa using (disjoint_of_subset_left (mr_subset_markSet marks r j) hd).symm
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa using disjoint_of_subset_left (mr_subset_markSet marks r i) hd
      | cast j => simpa using h.sep i j (fun hji ↦ hij (congrArg _ hji))
  · intro w hw
    simpa using (mem_union.mp (markSet_snoc marks r g ▸ hw)).elim (ho w) (hn w)

/-- Terminal conditions convert a prefix guard into the all-endpoint path condition. -/
theorem good_of_guard [DecidableEq V] [DecidableEq W] {marks : V → V → Finset W}
    {near : W → Finset V} {a b : V} {r : Trace k V} (h : Guard marks near a r)
    (hb : b ∉ insert a (coreSet r)) (ha' : ∀ w ∈ markSet marks r, a ∉ near w)
    (hb' : ∀ w ∈ markSet marks r, b ∉ near w) : Good marks near a b r := by
  have hne : b ≠ a := fun h ↦ hb (mem_insert.mpr (.inl h))
  refine ⟨hne.symm,h.inj,fun i ↦ ⟨h.fresh i, ?_⟩,h.sep,?_⟩
  · intro he
    exact hb (mem_insert_of_mem (he ▸ locals_mem_coreSet r i))
  · intro i w hw
    exact ⟨ha' w (mr_subset_markSet marks r i hw), hb' w (mr_subset_markSet marks r i hw)⟩

theorem coreSet_card_le [DecidableEq V] (r : Trace k V) : (coreSet r).card ≤ 4 * k := by
  have h : Fintype.card Pattern.Cell = 4 := by decide
  simpa [coreSet,Fintype.card_prod,h,Nat.mul_comm] using (card_image_le (s := univ) (f := locals r))

theorem markSet_card_le [DecidableEq W] (marks : V → V → Finset W) (r : Trace k V)
    (B : ℕ) (hm : ∀ i, (mr marks (r i)).card ≤ B) : (markSet marks r).card ≤ k * B := by
  calc
    (markSet marks r).card ≤ ∑ i, (mr marks (r i)).card := card_biUnion_le
    _ ≤ ∑ _i : Fin k, B := sum_le_sum fun i _ ↦ hm i
    _ = k * B := by simp

end E713.PPath
