import Mathlib
set_option autoImplicit false
namespace Erdos104.RankSweep
variable {α ε β : Type*} [LinearOrder β]
structure TieOrder (active : Finset α) (height : α → β) (M : Finset ε) (b c : ε → α) where
  u : List α
  nodup : u.Nodup
  mem_iff : ∀ {i}, i ∈ u ↔ i ∈ active
  sorted : u.Pairwise (fun i j => height i ≤ height j)
  marked : ∀ {e}, e ∈ M → ∃ r : ℕ, u[r]? = some (b e) ∧ u[r + 1]? = some (c e)
namespace TieOrder
section Construction
variable (active : Finset α) (height : α → β) (M : Finset ε) (b c : ε → α)
variable (hb : ∀ e ∈ M, b e ∈ active) (hc : ∀ e ∈ M, c e ∈ active)
    (hne : ∀ e ∈ M, b e ≠ c e) (heq : ∀ e ∈ M, height (b e) = height (c e))
    (hinj : Set.InjOn (fun e => height (b e)) (M : Set ε))
include hb hc hne heq hinj
private theorem exists_block (z : β) :
    ∃ block : List α, block.Nodup ∧ (∀ i, i ∈ block ↔ i ∈ active ∧ height i = z) ∧
      ∀ e ∈ M, height (b e) = z → ∃ rest, block = b e :: c e :: rest := by
  classical
  let fiber := active.filter (fun i => height i = z)
  have mem_fiber {i : α} : i ∈ fiber ↔ i ∈ active ∧ height i = z := Finset.mem_filter
  by_cases h : ∃ e ∈ M, height (b e) = z
  · obtain ⟨p, hp, hz⟩ := h
    have hbp : b p ∈ fiber := mem_fiber.mpr ⟨hb p hp, hz⟩
    have hcp : c p ∈ fiber := mem_fiber.mpr ⟨hc p hp, (heq p hp).symm.trans hz⟩
    let rest := ((fiber.erase (b p)).erase (c p)).toList
    refine ⟨b p :: c p :: rest, ?_, ?_, ?_⟩
    · simp [rest, hne p hp, Finset.mem_erase, Finset.nodup_toList]
    · intro i
      rw [← mem_fiber]
      by_cases h₁ : i = b p
      · simp [h₁, hbp]
      by_cases h₂ : i = c p
      · simp [h₂, hcp]
      simp [rest, Finset.mem_erase, h₁, h₂]
    · intro e he hz'
      have hsame : e = p := hinj he hp (hz'.trans hz.symm)
      exact hsame ▸ ⟨rest, rfl⟩
  · exact ⟨fiber.toList, fiber.nodup_toList, fun _ => Finset.mem_toList.trans mem_fiber,
      fun e he hz => (h ⟨e, he, hz⟩).elim⟩
noncomputable def build : TieOrder active height M b c := by
  classical
  choose block hn hm hfront using exists_block active height M b c hb hc hne heq hinj
  let zs := (active.image height).sort
  have hz {i : α} (hi : i ∈ active) : height i ∈ zs :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem height hi)
  refine ⟨zs.flatMap block, ?_, ?_, ?_, ?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun z _ => hn z, ((active.image height).sort_nodup _).imp ?_⟩
    intro s t hst i hi hj
    exact hst (((hm s i).mp hi).2.symm.trans ((hm t i).mp hj).2)
  · intro i
    rw [List.mem_flatMap]
    exact ⟨fun ⟨z, _, hi⟩ => ((hm z i).mp hi).1,
      fun hi => ⟨height i, hz hi, (hm _ i).mpr ⟨hi, rfl⟩⟩⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro z _
      apply List.pairwise_of_forall_mem_list
      intro i hi j hj
      exact (((hm z i).mp hi).2.trans ((hm z j).mp hj).2.symm).le
    · apply ((active.image height).pairwise_sort (· ≤ ·)).imp
      intro s t hst i hi j hj
      calc height i = s := ((hm s i).mp hi).2
           _ ≤ t := hst
           _ = height j := ((hm t j).mp hj).2.symm
  · intro e he
    obtain ⟨pre, post, hzs⟩ := List.mem_iff_append.mp (hz (hb e he))
    obtain ⟨rest, hblock⟩ := hfront (height (b e)) e he rfl
    have hrow : zs.flatMap block =
        pre.flatMap block ++ b e :: c e :: (rest ++ post.flatMap block) := by
      simp only [hzs, List.flatMap_append, List.flatMap_cons, hblock, List.cons_append]
    refine ⟨(pre.flatMap block).length, ?_, ?_⟩
    · rw [hrow, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    · rw [hrow, List.getElem?_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left]; rfl
end Construction
variable {active : Finset α} {height : α → β} {M : Finset ε} {b c : ε → α}
    (T : TieOrder active height M b c)
section Indices
variable [BEq α] [LawfulBEq α]
theorem height_le_of_idxOf_lt {i j : α} (hi : i ∈ active) (hj : j ∈ active)
    (hij : T.u.idxOf i < T.u.idxOf j) : height i ≤ height j := by
  simpa only [List.getElem_idxOf] using List.pairwise_iff_getElem.mp T.sorted _ _
    (List.idxOf_lt_length_iff.mpr (T.mem_iff.mpr hi))
    (List.idxOf_lt_length_iff.mpr (T.mem_iff.mpr hj)) hij
private theorem idxOf_of_entry {u : List α} (hn : u.Nodup) {i : α} {r : ℕ}
    (h : u[r]? = some i) : u.idxOf i = r := by
  obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact hn.idxOf_getElem r hr
theorem marked_getElem? {e : ε} (he : e ∈ M) :
    T.u[T.u.idxOf (b e)]? = some (b e) ∧ T.u[T.u.idxOf (b e) + 1]? = some (c e) := by
  obtain ⟨r, h₁, h₂⟩ := T.marked he
  rw [idxOf_of_entry T.nodup h₁]
  exact ⟨h₁, h₂⟩
theorem marked_valid {e : ε} (he : e ∈ M) : T.u.idxOf (b e) + 1 < T.u.length := by
  obtain ⟨hr, _⟩ := List.getElem?_eq_some_iff.mp (T.marked_getElem? he).2
  exact hr
end Indices
end TieOrder
end Erdos104.RankSweep
