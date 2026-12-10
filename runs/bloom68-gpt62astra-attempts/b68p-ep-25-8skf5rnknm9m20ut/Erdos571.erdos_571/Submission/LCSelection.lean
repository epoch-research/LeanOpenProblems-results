import Submission.Contracts

/-! Two finite selection principles for the low-path case. -/
namespace E571.LC
open Finset Function

/-- A single position coloring retains at least `n⁻ⁿ` of the injective tuples.
To double count without probabilities, overwrite the colors on a tuple with its
position labels, recording just the `n` overwritten colors. -/
theorem position_coloring {V : Type} [Fintype V] {n : ℕ} [NeZero n]
    (S : Finset (Fin n → V)) (hinj : ∀ p ∈ S, Injective p) :
    ∃ c : V → Fin n, S.card ≤ n^n * (open Classical in
      (S.filter fun p ↦ ∀ i, c (p i) = i).card) := by
  classical
  let C := (univ : Finset (V → Fin n))
  let r (p : Fin n → V) (c : V → Fin n) := ∀ i, c (p i) = i
  have lower (p) (hp : p ∈ S) : C.card ≤ (C.filter (r p)).card * n^n := by
    let paint (c : V → Fin n) (v : V) : Fin n := if h : ∃ i, p i = v then h.choose else c v
    have hpaint (c) : r p (paint c) := by
      intro i
      dsimp [paint]
      split
      next h => exact hinj p hp h.choose_spec
      next h => exact (h ⟨i, rfl⟩).elim
    let record (c : V → Fin n) := (paint c, c ∘ p)
    calc C.card ≤ ((C.filter (r p)) ×ˢ (univ : Finset (Fin n → Fin n))).card := by
           apply card_le_card_of_injOn record
           · intro c _
             exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpaint c⟩, mem_univ _⟩
           · intro c _ d _ heq
             funext v
             by_cases hv : ∃ i, p i = v
             · obtain ⟨i, rfl⟩ := hv
               exact congrFun (congrArg Prod.snd heq) i
             · simpa only [record, paint, dif_neg hv] using congrFun (congrArg Prod.fst heq) v
         _ = _ := by simp
  let count (c : V → Fin n) := (S.filter fun p ↦ r p c).card
  obtain ⟨c, _, best⟩ := C.exists_max_image count univ_nonempty
  refine ⟨c, Nat.le_of_mul_le_mul_right (c := C.card) ?_ (card_pos.mpr univ_nonempty)⟩
  calc S.card*C.card = ∑ _ ∈ S, C.card := by simp
       _ ≤ ∑ p ∈ S, (C.filter (r p)).card * n^n := sum_le_sum lower
       _ = (∑ c ∈ C, count c) * n^n := by
         rw [← sum_mul]
         congr 1
         exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
       _ ≤ (C.card * count c) * n^n := Nat.mul_le_mul_right _ (by
         simpa using C.sum_le_card_nsmul count (count c) best)
       _ = _ := by change _ = (n^n * count c) * C.card; ac_rfl

/-- A maximal mutually compatible subfamily covers the family by its conflict
neighborhoods. `r` includes self-conflict. -/
theorem thin {α : Type*} (S : Finset α) (r : α → α → Prop) (refl : ∀ a, r a a)
    (sym : ∀ a b, r a b → r b a) (D : ℕ)
    (degree : ∀ a ∈ S, (open Classical in (S.filter (r a)).card) ≤ D) :
    ∃ U ⊆ S, S.card ≤ U.card*D ∧ ∀ a ∈ U, ∀ b ∈ U, r a b → a = b := by
  classical
  let ok (U : Finset α) := ∀ a ∈ U, ∀ b ∈ U, r a b → a = b
  let sets := S.powerset.filter ok
  have hne : ∅ ∈ sets := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [ok]⟩
  obtain ⟨U, hU, hmax⟩ := sets.exists_max_image card ⟨∅, hne⟩
  obtain ⟨hsub, hu⟩ := mem_filter.mp hU
  have hUS := mem_powerset.mp hsub
  have cover : S ⊆ U.biUnion (fun a ↦ S.filter (r a)) := by
    intro b hb
    by_contra h
    have hn (a) (ha : a ∈ U) : ¬r a b := fun hr ↦
      h (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hb, hr⟩⟩)
    have hbU : b ∉ U := fun hbU ↦ hn b hbU (refl b)
    have hi : insert b U ∈ sets := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb hUS), ?_⟩
      intro i hi j hj hij
      rcases mem_insert.mp hi with hib | hiU
      · rcases mem_insert.mp hj with hjb | hjU
        · exact hib.trans hjb.symm
        · exact (hn j hjU (hib ▸ sym _ _ hij)).elim
      · rcases mem_insert.mp hj with hjb | hjU
        · exact (hn i hiU (hjb ▸ hij)).elim
        · exact hu i hiU j hjU hij
    have := hmax _ hi
    simp [hbU] at this
  exact ⟨U, hUS, (card_le_card cover).trans (card_biUnion_le_card_mul _ _ D
    fun a ha ↦ degree a (hUS ha)), hu⟩

end E571.LC
