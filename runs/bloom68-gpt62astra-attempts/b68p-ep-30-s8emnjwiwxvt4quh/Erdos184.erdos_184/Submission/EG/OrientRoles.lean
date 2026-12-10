import Submission.EG.OrientPairs

/-! # Pairing the loose incidences from the leaves up

Gather the skipped incidences in two lists, one for each role, in increasing
level order. A prefix in levels gives a prefix of the corresponding list.
Pair from the front, leaving just the two final slots to be dealt with by parity.
-/

namespace EG184.Orient
open Finset
variable {α : Type*}

/-- The signed contribution of a multiset of incidences to divergence. -/
def signed (b : α → Bool) : Multiset α →+ ℤ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun a => if b a then (1 : ℤ) else -1))

private theorem signed_list (b : α → Bool) (s : List α) :
    signed b (s : Multiset α) = (s.map fun a => if b a then (1 : ℤ) else -1).sum := rfl

private theorem two_signs (b : α → Bool) {a c : α} (h : b a ≠ b c) :
    (if b a then (1 : ℤ) else -1) + (if b c then 1 else -1) = 0 := by
  cases ha : b a <;> cases hc : b c <;> simp_all

theorem signed_pairs_zero (b : α → Bool) (P : List (α × α))
    (h : ∀ p ∈ P, b p.1 ≠ b p.2) : signed b (slots P : Multiset α) = 0 := by
  induction P with
  | nil => exact map_zero _
  | cons p P ih =>
    have hp := two_signs b (h p List.mem_cons_self)
    have ht := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simpa only [signed_list, slots_cons, List.map_cons, List.sum_cons, ← add_assoc, hp,
      zero_add] using ht

/-- A prefix consists of canceling whole pairs and at most one extra sign. -/
private theorem prefix_aux (b : α → Bool) (tail : List α) : ∀ s : List α,
    (∀ p ∈ pairs (s ++ tail), b p.1 ≠ b p.2) → |signed b (s : Multiset α)| ≤ 1
  | [], _ => by simp
  | [a], _ => by rw [signed_list]; cases h : b a <;> simp [h]
  | a :: c :: s, h => by
    have hp := two_signs b (h (a,c) List.mem_cons_self)
    have ht := prefix_aux b tail s fun q hq => h q (List.mem_cons_of_mem _ hq)
    simpa only [signed_list, List.map_cons, List.sum_cons, ← add_assoc, hp, zero_add] using ht

private def gather (f : ℕ → List α) (j : ℕ) : List α := (List.range j).flatMap f

private theorem gather_succ (f : ℕ → List α) (j : ℕ) :
    gather f (j+1) = gather f j ++ f j := by simp [gather,List.range_succ]

private theorem gather_prefix (f : ℕ → List α) {j K : ℕ} (h : j ≤ K) :
    List.IsPrefix (gather f j) (gather f K) := by
  induction K, h using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ k _ ih => rw [gather_succ]; exact ih.trans (List.prefix_append ..)

private theorem gather_mass (f : ℕ → List α) (j : ℕ) :
    (gather f j : Multiset α) = ∑ l ∈ range j, (f l : Multiset α) := by
  induction j with
  | zero => simp [gather]
  | succ j ih => rw [gather_succ, ← Multiset.coe_add, ih, sum_range_succ]

private theorem gather_slots (P : ℕ → List (α × α)) (j : ℕ) :
    slots (gather P j) = gather (fun l => slots (P l)) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [gather_succ, slots_append, ih, gather_succ]

private theorem gather_bound (b : α → Bool) (f : ℕ → List α) {j K : ℕ} (hj : j ≤ K)
    (h : ∀ p ∈ pairs (gather f K), b p.1 ≠ b p.2) :
    |∑ l ∈ range j, signed b (f l : Multiset α)| ≤ 1 := by
  rw [← map_sum, ← gather_mass]
  obtain ⟨t,ht⟩ := gather_prefix f hj
  exact prefix_aux b t _ (ht ▸ h)

/-- Combine the already paired incidences with the two lists of loose ones.
Their last entries are paired with one another exactly when both lengths are odd. -/
private theorem finish_pairs (P : List (α × α)) (L R : List α) (N : Multiset α)
    (hN : (slots P : Multiset α) + (L : Multiset α) + (R : Multiset α) = N)
    (he : Even N.card) : ∃ Q : List (α × α), (slots Q : Multiset α) = N ∧
      P ⊆ Q ∧ pairs L ⊆ Q ∧ pairs R ⊆ Q := by
  let A := P ++ pairs L ++ pairs R
  let T := lastLoose L ++ lastLoose R
  have splitList (s : List α) : (slots (pairs s) : Multiset α) + (lastLoose s : Multiset α) = s := by
    rw [Multiset.coe_add, slots_pairs]
  have ha : (slots A : Multiset α) + (T : Multiset α) = N := calc
    _ = (slots P : Multiset α) + ((slots (pairs L) : Multiset α) + (lastLoose L : Multiset α)) +
        ((slots (pairs R) : Multiset α) + (lastLoose R : Multiset α)) := by
      simp only [A,T,slots_append,← Multiset.coe_add]; ac_rfl
    _ = N := by rwa [splitList, splitList]
  obtain ⟨k,hk⟩ := he
  have hc := congrArg Multiset.card ha
  simp only [Multiset.card_add, Multiset.coe_card, length_slots] at hc
  have hT : Even T.length := Nat.even_iff.mpr (by omega)
  refine ⟨A ++ pairs T, ?_, ?_, ?_, ?_⟩
  · simpa only [slots_append, slots_pairs_even T hT, ← Multiset.coe_add] using ha
  all_goals intro p hp; simp [A,hp]

/-- Complete the per-cut pairs at a vertex. Any coloring respecting the completed
pairs has discrepancy at most one in *each* role, for *every* level prefix. -/
theorem vertex_matching (K : ℕ) (P : ℕ → List (α × α)) (s : ℕ → Option α)
    (side : ℕ → Prop) [DecidablePred side] (N : Multiset α) (he : Even N.card)
    (hN : (∑ l ∈ range K, ((slots (P l) : Multiset α) + ((s l).toList : Multiset α))) = N) :
    ∃ Q : List (α × α), (slots Q : Multiset α) = N ∧
      (∀ l < K, P l ⊆ Q) ∧
      ∀ b : α → Bool, (∀ p ∈ Q, b p.1 ≠ b p.2) → ∀ j ≤ K,
        (|∑ l ∈ range j, if side l then signed b ((s l).toList : Multiset α) else 0| ≤ 1) ∧
        (|∑ l ∈ range j, if side l then 0 else signed b ((s l).toList : Multiset α)| ≤ 1) := by
  let L (l : ℕ) := if side l then (s l).toList else []
  let R (l : ℕ) := if side l then [] else (s l).toList
  have hLR (l) : (L l : Multiset α) + (R l : Multiset α) = (s l).toList := by
    by_cases h : side l <;> simp [L,R,h]
  have hm : (slots (gather P K) : Multiset α) + (gather L K : Multiset α) + (gather R K : Multiset α) = N := by
    rw [add_assoc, gather_slots, gather_mass, gather_mass, gather_mass, ← sum_add_distrib,
      ← sum_add_distrib, ← hN]
    exact sum_congr rfl fun l _ => by rw [hLR]
  obtain ⟨Q,hQ,hloc,hL,hR⟩ := finish_pairs _ _ _ N hm he
  refine ⟨Q,hQ,?_,?_⟩
  · intro l hl p hp
    exact hloc (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hp⟩)
  · intro b hb j hj
    have el (l) : signed b (L l : Multiset α) = if side l then signed b ((s l).toList : Multiset α) else 0 := by
      by_cases h : side l <;> simp [L,h]
    have er (l) : signed b (R l : Multiset α) = if side l then 0 else signed b ((s l).toList : Multiset α) := by
      by_cases h : side l <;> simp [R,h]
    constructor
    · simpa only [el] using gather_bound b L hj (fun p hp => hb p (hL hp))
    · simpa only [er] using gather_bound b R hj (fun p hp => hb p (hR hp))

end EG184.Orient
