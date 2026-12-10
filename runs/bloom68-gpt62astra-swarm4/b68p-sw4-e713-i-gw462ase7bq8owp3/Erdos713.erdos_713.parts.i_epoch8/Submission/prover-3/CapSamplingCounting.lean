import Submission.CapPreparationDefs

/-! Finite double counting and greedy selection tools for the root screen. -/
namespace Cap713.Sample
open Finset
open scoped Classical
noncomputable section

def size {α : Type*} (S : Finset α) : ℝ := S.card
@[simp] lemma size_univ {α : Type*} [Fintype α] : size (univ : Finset α) = Fintype.card α := rfl
@[simp] lemma size_univ_fin (n : ℕ) : size (univ : Finset (Fin n)) = n := by simp
lemma size_nonneg {α : Type*} (S : Finset α) : 0 ≤ size S := Nat.cast_nonneg _
lemma size_mono {α : Type*} {S T : Finset α} (h : S ⊆ T) : size S ≤ size T := by
  unfold size; exact_mod_cast card_le_card h
lemma size_le_univ {α : Type*} [Fintype α] (S : Finset α) : size S ≤ Fintype.card α :=
  size_mono (subset_univ S)
lemma size_sdiff {α : Type*} [DecidableEq α] {S T : Finset α} : size S - size T ≤ size (S \ T) := by
  have h := card_le_card_sdiff_add_card (s := S) (t := T)
  unfold size; exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
lemma size_union_le {α : Type*} [DecidableEq α] (S T : Finset α) : size (S ∪ T) ≤ size S + size T := by
  unfold size; exact_mod_cast card_union_le S T
lemma size_biUnion {α ν : Type*} [DecidableEq ν] (S : Finset α) (f : α → Finset ν) (d : ℝ)
    (hf : ∀ x ∈ S, size (f x) ≤ d) : size (S.biUnion f) ≤ size S * d := by
  calc
    _ ≤ ∑ x ∈ S, size (f x) := by unfold size; exact_mod_cast card_biUnion_le
    _ ≤ ∑ _x ∈ S, d := sum_le_sum hf
    _ = _ := by simp [size]

lemma sum_size_fibers {α V : Type*} [Fintype V] [DecidableEq V] (S : Finset α) (A : α → Finset V) :
    ∑ v : V, size (S.filter fun x => v ∈ A x) = ∑ x ∈ S, size (A x) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := (univ : Finset V)) (fun x v => v ∈ A x)
  simpa [size, bipartiteAbove, bipartiteBelow] using (congrArg (Nat.cast : ℕ → ℝ) h.symm)

lemma sum_popular {V : Type*} [Fintype V] (f : V → ℝ) {T B : ℝ} (hT : 0 ≤ T)
    (hB : ∀ v, f v ≤ B) :
    ∑ v, f v ≤ (Fintype.card V : ℝ) * T + size (univ.filter fun v => T ≤ f v) * B := by
  calc
    _ ≤ ∑ v, (T + if T ≤ f v then B else 0) := by
      apply sum_le_sum; intro v _; split_ifs with h
      · linarith [hB v]
      · linarith
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [size]

lemma shared_target {α V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] (S : Finset α) (A : α → Finset V)
    (d : ℝ) (hA : ∀ x ∈ S, d * Fintype.card V ≤ size (A x)) :
    ∃ v : V, size S * d ≤ size (S.filter fun x => v ∈ A x) := by
  have hsum : ∑ _v : V, size S * d ≤ ∑ v : V, size (S.filter fun x => v ∈ A x) := by
    rw [sum_size_fibers]
    calc
      _ = ∑ _x ∈ S, d * Fintype.card V := by simp [size]; ring
      _ ≤ _ := sum_le_sum hA
  obtain ⟨v, _, hv⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨v, hv⟩

/-- Simultaneously choose targets, retaining many common sources. Each source is allowed
its own directed conflict lists: for each pair of targets one orientation avoids the list. -/
theorem select_columns {α V J : Type*} [DecidableEq V] [Fintype V] [Nonempty V] [Fintype J]
    (S₀ : Finset α) (row : α → Finset V) (ban : α → V → Finset V)
    (d M : ℝ) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hrow : ∀ x ∈ S₀, d * Fintype.card V + Fintype.card J * M ≤ size (row x))
    (hban : ∀ x ∈ S₀, ∀ y ∈ row x, size (ban x y) ≤ M) :
    ∃ (f : J → V) (S : Finset α), S ⊆ S₀ ∧ size S₀ * d ^ Fintype.card J ≤ size S ∧
      (∀ x ∈ S, ∀ j, f j ∈ row x) ∧ (∀ x ∈ S, ∀ j k : J, j ≠ k →
        f j ∉ ban x (f k) ∨ f k ∉ ban x (f j)) := by
  classical
  suffices aux : ∀ U : Finset J, ∃ (f : J → V) (S : Finset α), S ⊆ S₀ ∧
      size S₀ * d ^ U.card ≤ size S ∧ (∀ x ∈ S, ∀ j ∈ U, f j ∈ row x) ∧
      (∀ x ∈ S, ∀ j ∈ U, ∀ k ∈ U, j ≠ k → f j ∉ ban x (f k) ∨ f k ∉ ban x (f j)) by
    simpa using aux univ
  intro U; induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice inferInstance, S₀, by simp, by simp, by simp, by simp⟩
  | @insert u U hu ih =>
    obtain ⟨f, S, hS, hsz, hr, hb⟩ := ih
    let A (x : α) := row x \ U.biUnion (fun j => ban x (f j))
    have hA (x) (hx : x ∈ S) : d * Fintype.card V ≤ size (A x) := by
      have h₁ := (size_biUnion U (fun j => ban x (f j)) M
        (fun j hj => hban x (hS hx) (f j) (hr x hx j hj))).trans
        (mul_le_mul_of_nonneg_right (size_le_univ U) hM)
      exact le_trans (by linarith [hrow x (hS hx)]) size_sdiff
    obtain ⟨v,hv⟩ := shared_target S A d hA
    refine ⟨Function.update f u v, S.filter (fun x => v ∈ A x),
      fun x hx => hS (mem_filter.mp hx).1, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hu, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hsz hd).trans hv
    · intro x hx j hj
      obtain ⟨hx, hvx⟩ := mem_filter.mp hx
      rcases mem_insert.mp hj with rfl | hj
      · simpa using (mem_sdiff.mp hvx).1
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)] using hr x hx j hj
    · intro x hx j hj k hk hjk
      obtain ⟨hx, hvx⟩ := mem_filter.mp hx
      have hnew (j) (hj : j ∈ U) : v ∉ ban x (f j) :=
        fun h => (mem_sdiff.mp hvx).2 (mem_biUnion.mpr ⟨j,hj,h⟩)
      rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hk with rfl | hk
      · exact (hjk rfl).elim
      · left; simpa [Function.update_of_ne hjk.symm] using hnew k hk
      · right; simpa [Function.update_of_ne hjk] using hnew j (mem_of_mem_insert_of_ne hj hjk)
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hu),
          Function.update_of_ne (ne_of_mem_of_not_mem hk hu)] using hb x hx j hj k hk hjk

/-- Greedy transversal with directed conflicts. An earlier list need only have a
small intersection with the current candidate set. -/
theorem select_rows {I V : Type*} [DecidableEq V] [Fintype I] [Nonempty V]
    (A : I → Finset V) (ban : V → Finset V) (M : ℝ) (hM : 0 ≤ M)
    (large : ∀ i, Fintype.card I * M < size (A i))
    (small : ∀ i k, ∀ x ∈ A k, size (A i ∩ ban x) ≤ M) :
    ∃ f : I → V, (∀ i, f i ∈ A i) ∧ ∀ i k, i ≠ k → f k ∉ ban (f i) ∨ f i ∉ ban (f k) := by
  classical
  suffices aux : ∀ U : Finset I, ∃ f : I → V, (∀ i ∈ U, f i ∈ A i) ∧
      ∀ i ∈ U, ∀ k ∈ U, i ≠ k → f k ∉ ban (f i) ∨ f i ∉ ban (f k) by
    simpa using aux univ
  intro U; induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice inferInstance, by simp, by simp⟩
  | @insert u U hu ih =>
    obtain ⟨f,hf,hpair⟩ := ih
    let B := U.biUnion fun i => A u ∩ ban (f i)
    have hB : size B < size (A u) :=
      (size_biUnion U _ M fun i hi => small u i _ (hf i hi)).trans_lt
        ((mul_le_mul_of_nonneg_right (size_le_univ U) hM).trans_lt (large u))
    have hne : (A u \ B).Nonempty := by
      by_contra! h
      have hle := size_mono (sdiff_eq_empty_iff_subset.mp h)
      linarith
    obtain ⟨v,hv⟩ := hne
    obtain ⟨hv, hvB⟩ := mem_sdiff.mp hv
    have hnew (i) (hi : i ∈ U) : v ∉ ban (f i) :=
      fun h => hvB (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hv,h⟩⟩)
    refine ⟨Function.update f u v, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using hv
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi hu)] using hf i hi
    · intro i hi k hk hik
      rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hk with rfl | hk
      · exact (hik rfl).elim
      · right; simpa [Function.update_of_ne hik.symm] using hnew k hk
      · left; simpa [Function.update_of_ne hik] using hnew i (mem_of_mem_insert_of_ne hi hik)
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi hu),
          Function.update_of_ne (ne_of_mem_of_not_mem hk hu)] using hpair i hi k hk hik
end
end Cap713.Sample
