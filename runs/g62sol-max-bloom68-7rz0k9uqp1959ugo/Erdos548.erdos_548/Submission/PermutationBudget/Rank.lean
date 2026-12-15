import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Finite permutation rank calculus for the complementary halves proof. -/
namespace BernoulliHalves
open scoped BigOperators
open List
variable {α : Type*} [DecidableEq α]

/-- The orders of a finite set, without multiplicities. -/
noncomputable def orders (S : Finset α) : Finset (List α) := S.toList.permutations.toFinset

lemma mem_orders {S : Finset α} {l : List α} :
    l ∈ orders S ↔ l.Nodup ∧ l.toFinset = S := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr S.nodup_toList, by simpa using List.toFinset_eq_of_perm _ _ h⟩
  · rintro ⟨hn, hs⟩
    apply List.perm_of_nodup_nodup_toFinset_eq hn S.nodup_toList
    simpa using hs

lemma orders_card (S : Finset α) : (orders S).card = S.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, Finset.length_toList]

lemma length_of_mem_orders {S : Finset α} {l : List α} (h : l ∈ orders S) :
    l.length = S.card := by
  rcases mem_orders.mp h with ⟨hn, hs⟩
  rw [← hs, List.toFinset_card_of_nodup hn]

noncomputable section
open Classical

/-- First success; the sentinel on failure is one past the length. -/
def hit (F : Finset α → Prop) (s : Finset α) : List α → ℕ
  | [] => if F s then 0 else 1
  | a :: l => if F s then 0 else 1 + hit F (insert a s) l

/-- Preserve everything up to the first success and reverse what remains. -/
def flipTail (F : Finset α → Prop) (s : Finset α) : List α → List α
  | [] => []
  | a :: l => if F s then (a :: l).reverse else a :: flipTail F (insert a s) l

lemma hit_le (F : Finset α → Prop) (s : Finset α) (l : List α) : hit F s l ≤ l.length + 1 := by
  induction l generalizing s with
  | nil => simp only [hit, List.length_nil]; split <;> omega
  | cons a l ih =>
    by_cases h : F s
    · simp [hit, h]
    · have := ih (insert a s)
      simp only [hit, h, if_false, List.length_cons]
      omega

lemma flipTail_perm (F : Finset α → Prop) (s : Finset α) (l : List α) :
    (flipTail F s l).Perm l := by
  induction l generalizing s with
  | nil => simp [flipTail]
  | cons a l ih =>
    by_cases h : F s
    · simpa [flipTail, h] using (List.reverse_perm (a :: l))
    · simpa [flipTail, h] using (ih (insert a s)).cons a

lemma flipTail_of_true {F : Finset α → Prop} {s : Finset α} (h : F s) (l : List α) :
    flipTail F s l = l.reverse := by cases l <;> simp [flipTail, h]

lemma flipTail_flipTail (F : Finset α → Prop) (s : Finset α) (l : List α) :
    flipTail F s (flipTail F s l) = l := by
  induction l generalizing s with
  | nil => simp [flipTail]
  | cons a l ih =>
    by_cases h : F s
    · rw [flipTail_of_true h, flipTail_of_true h, List.reverse_reverse]
    · simp [flipTail, h, ih]

lemma flipTail_eq (F : Finset α → Prop) (s : Finset α) (l : List α) :
    flipTail F s l = l.take (hit F s l) ++ (l.drop (hit F s l)).reverse := by
  induction l generalizing s with
  | nil => simp [flipTail]
  | cons a l ih =>
    by_cases h : F s
    · simp [flipTail, hit, h]
    · rw [flipTail, if_neg h, hit, if_neg h, ih]
      simp [Nat.add_comm]

lemma hit_true_at {F : Finset α → Prop} {s : Finset α} {l : List α}
    (h : hit F s l ≤ l.length) : F (s ∪ (l.take (hit F s l)).toFinset) := by
  induction l generalizing s with
  | nil =>
    by_cases hF : F s
    · simp [hF]
    · simp [hit, hF] at h
  | cons a l ih =>
    by_cases hF : F s
    · simp [hit, hF]
    · have h' : hit F (insert a s) l ≤ l.length := by
        simp only [hit, hF, if_false, List.length_cons] at h
        omega
      rw [hit, if_neg hF, Nat.add_comm, List.take_succ_cons, List.toFinset_cons]
      convert ih h' using 1
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

lemma hit_le_of_true_take {F : Finset α → Prop} {s : Finset α} {l : List α} {i : ℕ}
    (hi : i ≤ l.length) (h : F (s ∪ (l.take i).toFinset)) : hit F s l ≤ i := by
  induction l generalizing s i with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hi
    subst i
    simpa [hit] using h
  | cons a l ih =>
    by_cases hF : F s
    · simp [hit, hF]
    · cases i with
      | zero => simp_all
      | succ i =>
        simp only [List.take_succ_cons, List.toFinset_cons] at h
        have h' : F (insert a s ∪ (l.take i).toFinset) := by
          convert h using 1
          ext z
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        have hh := ih (s := insert a s) (i := i) (by simpa using hi) h'
        simp only [hit, hF, if_false]
        omega

lemma hit_le_iff {F : Finset α → Prop} (hF : Monotone F) {s : Finset α} {l : List α}
    {i : ℕ} (hi : i ≤ l.length) : hit F s l ≤ i ↔ F (s ∪ (l.take i).toFinset) := by
  refine ⟨fun h => hF ?_ (hit_true_at (h.trans hi)), hit_le_of_true_take hi⟩
  apply Finset.union_subset_union_right
  intro x hx
  have hx' : x ∈ l.take (hit F s l) := by simpa using hx
  have hmem := List.mem_of_mem_take hx'
  exact List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt hmem).mpr
    (((List.mem_take_iff_idxOf_lt hmem).mp hx').trans_le h))

lemma hit_le_fusion {A B C : Finset α → Prop}
    (hC : ∀ {u v}, A u → B v → Disjoint u v → C (u ∪ v))
    {l : List α} (hl : l.Nodup) :
    hit C ∅ (flipTail B ∅ l) ≤ hit B ∅ l + hit A ∅ l.reverse := by
  let j := hit B ∅ l
  let i := hit A ∅ l.reverse
  change hit C ∅ (flipTail B ∅ l) ≤ j+i
  by_cases h : j+i ≤ l.length
  · have hB : B (l.take j).toFinset := by
      simpa [j] using hit_true_at (F := B) (s := ∅) (l := l) (by omega : j ≤ l.length)
    have hA : A (l.reverse.take i).toFinset := by
      have hi : i ≤ l.reverse.length := by simp; omega
      simpa [i] using hit_true_at (F := A) (s := ∅) (l := l.reverse) hi
    have hs : i ≤ (l.drop j).reverse.length := by simp; omega
    have hEq : (l.drop j).reverse.take i = l.reverse.take i := by
      calc
        _ = ((l.take j ++ l.drop j).reverse).take i := by
          rw [List.reverse_append, List.take_append_of_le_length hs]
        _ = _ := by rw [List.take_append_drop]
    have ht : (flipTail B ∅ l).take (j+i) = l.take j ++ l.reverse.take i := by
      rw [flipTail_eq]
      change (l.take j ++ (l.drop j).reverse).take (j+i) = _
      rw [List.take_append, List.length_take, Nat.min_eq_left (by omega : j ≤ l.length)]
      simp [hEq]
    have hd : Disjoint (l.reverse.take i).toFinset (l.take j).toFinset := by
      rw [← hEq]
      have hp : (l.take j ++ (l.drop j).reverse).Nodup :=
        ((List.Perm.refl (l.take j)).append (List.reverse_perm _)).nodup_iff.mpr
          (by rwa [List.take_append_drop])
      have hdp := (List.nodup_append'.mp hp).2.2
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have hh : x ∈ (l.drop j).reverse.take i := by simpa using hx
      exact hdp (by simpa using hx') (List.mem_of_mem_take hh)
    apply hit_le_of_true_take
    · simpa [(flipTail_perm B ∅ l).length_eq] using h
    · simpa [ht, List.toFinset_append, Finset.union_comm] using hC hA hB hd
  · have hh := hit_le C ∅ (flipTail B ∅ l)
    rw [(flipTail_perm B ∅ l).length_eq] at hh
    omega

/-- Unnormalized uniform sum of ranks. -/
def charge (F : Finset α → Prop) (S : Finset α) : ℕ :=
  ∑ l ∈ orders S, hit F ∅ l

lemma sum_involution_orders (f : List α → List α) (S : Finset α)
    (hp : ∀ l, (f l).Perm l) (hi : Function.Involutive f)
    (h : List α → ℕ) : (∑ l ∈ orders S, h (f l)) = ∑ l ∈ orders S, h l := by
  have hm : ∀ l ∈ orders S, f l ∈ orders S := by
    intro l hl
    obtain ⟨hn, hs⟩ := mem_orders.mp hl
    exact mem_orders.mpr ⟨(hp l).nodup_iff.mpr hn, (List.toFinset_eq_of_perm _ _ (hp l)).trans hs⟩
  refine Finset.sum_bij (fun l _ => f l) hm ?_ ?_ (fun _ _ => rfl)
  · intro u hu v hv huv
    exact hi.injective huv
  · intro v hv
    exact ⟨f v, hm _ hv, hi v⟩

lemma charge_fusion {A B C : Finset α → Prop}
    (hC : ∀ {u v}, A u → B v → Disjoint u v → C (u ∪ v)) (S : Finset α) :
    charge C S ≤ charge B S + charge A S := by
  unfold charge
  rw [← sum_involution_orders (flipTail B ∅) S (flipTail_perm B ∅) (flipTail_flipTail B ∅),
    ← sum_involution_orders List.reverse S List.reverse_perm List.reverse_reverse (hit A ∅),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ hl => hit_le_fusion hC (mem_orders.mp hl).1)

end
end BernoulliHalves
