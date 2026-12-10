import Mathlib
namespace Erdos104.MatchingWall
open Function
variable {E A B : Type*}
theorem exists_covering_matching (s : Finset E) (a : E → A) (b : E → B) :
    ∃ m : Finset E, m ⊆ s ∧ Set.InjOn a m ∧ Set.InjOn b m ∧
      ∀ x ∈ s, ∃ y ∈ m, a x = a y ∨ b x = b y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | @insert x s hxs ih =>
    obtain ⟨m, hms, hma, hmb, hcover⟩ := ih
    by_cases hx : ∃ y ∈ m, a x = a y ∨ b x = b y
    · refine ⟨m, hms.trans (Finset.subset_insert ..), hma, hmb, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact hcover z hz
    · have hxm : x ∉ m := fun h ↦ hxs (hms h)
      refine ⟨insert x m, Finset.insert_subset_insert x hms, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert hxm]
        exact ⟨hma, fun ⟨y, hy, he⟩ ↦ hx ⟨y, hy, Or.inl he.symm⟩⟩
      · rw [Finset.coe_insert, Set.injOn_insert hxm]
        exact ⟨hmb, fun ⟨y, hy, he⟩ ↦ hx ⟨y, hy, Or.inr he.symm⟩⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨_, Finset.mem_insert_self .., Or.inl rfl⟩
        · obtain ⟨y, hy, he⟩ := hcover z hz
          exact ⟨y, Finset.mem_insert_of_mem hy, he⟩
variable [DecidableEq A] [DecidableEq B]
theorem card_le_of_no_matching_sub_one (s : Finset E) (a : E → A) (b : E → B) {N k : ℕ}
    (ha : ∀ i, (s.filter fun x ↦ a x = i).card ≤ N)
    (hb : ∀ i, (s.filter fun x ↦ b x = i).card ≤ N)
    (h : ∀ f : Fin k ↪ E, (∀ j, f j ∈ s) → Injective (a ∘ f) → Injective (b ∘ f) → False) :
    s.card ≤ 2 * N * (k - 1) := by
  classical
  obtain ⟨m, hms, hma, hmb, hcover⟩ := exists_covering_matching s a b
  have hm : m.card < k := by
    by_contra! hkm
    obtain ⟨f, hf⟩ := Embedding.exists_of_card_le_finset (α := Fin k) (s := m)
      (by simpa only [Fintype.card_fin] using hkm)
    have hfm (j) : f j ∈ m := hf ⟨j, rfl⟩
    exact h f (fun j ↦ hms (hfm j))
      (fun {i j} hij ↦ f.injective (hma (hfm i) (hfm j) hij))
      (fun {i j} hij ↦ f.injective (hmb (hfm i) (hfm j) hij))
  let neighbors (y : E) := (s.filter fun x ↦ a x = a y) ∪ (s.filter fun x ↦ b x = b y)
  have hsub : s ⊆ m.biUnion neighbors := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hcover x hx
    refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_union.mpr ?_⟩
    exact he.imp (fun e ↦ Finset.mem_filter.mpr ⟨hx, e⟩) (fun e ↦ Finset.mem_filter.mpr ⟨hx, e⟩)
  have hdeg (y : E) : (neighbors y).card ≤ 2 * N :=
    (Finset.card_union_le _ _).trans (by simpa only [two_mul] using add_le_add (ha (a y)) (hb (b y)))
  calc
    s.card ≤ (m.biUnion neighbors).card := Finset.card_le_card hsub
    _ ≤ m.card * (2 * N) := Finset.card_biUnion_le_card_mul m neighbors _ (fun y _ ↦ hdeg y)
    _ = 2 * N * m.card := Nat.mul_comm ..
    _ ≤ 2 * N * (k - 1) := Nat.mul_le_mul_left _ (by omega)
end Erdos104.MatchingWall
