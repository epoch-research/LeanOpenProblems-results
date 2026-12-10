import FormalConjecturesUtil

/-!
# Bounded edge families and dense rectangles

All edges are ordered pairs; the two coordinate degree constraints are separate.
-/

namespace Erdos184.Semi

open Finset

/-- Inserting one edge preserves all fiber bounds if its own fiber has room. -/
private lemma fiber_bound_insert {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {T : Finset α} {e : α} {t : ℕ}
    (hbound : ∀ x, (T.filter (fun d => f d = x)).card ≤ t)
    (hroom : (T.filter (fun d => f d = f e)).card < t) (x : β) :
    ((insert e T).filter (fun d => f d = x)).card ≤ t := by
  rw [filter_insert]
  by_cases hx : f e = x
  · subst x
    rw [if_pos rfl]
    exact (card_insert_le _ _).trans hroom
  · rw [if_neg hx]
    exact hbound x

/-- A coordinate charges `t` distinct edges for each of its saturated vertices. -/
private lemma saturated_card_mul_le {α β : Type*} [DecidableEq β]
    (T : Finset α) (S : Finset β) (f : α → β) (t : ℕ) :
    (S.filter (fun x => t ≤ (T.filter (fun e => f e = x)).card)).card * t ≤ T.card := by
  let Z := S.filter (fun x => t ≤ (T.filter (fun e => f e = x)).card)
  calc
    Z.card * t = ∑ _x ∈ Z, t := by simp
    _ ≤ ∑ x ∈ Z, (T.filter (fun e => f e = x)).card :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ = (T.filter (fun e => f e ∈ Z)).card := sum_card_fiberwise_eq_card_filter T Z f
    _ ≤ T.card := card_filter_le _ _

/-- Either there are exactly `m` edges with both coordinate degrees bounded by `t`,
or a small subset of the two parts covers all but at most `m` edges. The parts need
not be disjoint, and the capacities may be zero. -/
theorem strong_link_or_cover {V : Type*} [DecidableEq V]
    (A B : Finset V) (E : Finset (V × V)) (hE : E ⊆ A ×ˢ B) (m t : ℕ) :
    (∃ T ⊆ E, T.card = m ∧
      (∀ x : V, (T.filter (fun e => e.1 = x)).card ≤ t) ∧
      (∀ y : V, (T.filter (fun e => e.2 = y)).card ≤ t)) ∨
    ∃ Z ⊆ A ∪ B, Z.card * t ≤ 2 * m ∧
      (E.filter (fun e => e.1 ∉ Z ∧ e.2 ∉ Z)).card ≤ m := by
  classical
  let good := E.powerset.filter fun T => T.card ≤ m ∧
    (∀ x : V, (T.filter (fun e => e.1 = x)).card ≤ t) ∧
    (∀ y : V, (T.filter (fun e => e.2 = y)).card ≤ t)
  obtain ⟨T, hT, hmax⟩ := good.exists_max_image card ⟨∅, by simp [good]⟩
  obtain ⟨hTE, hTm, hfst, hsnd⟩ := (show T ⊆ E ∧ _ from by
    simpa only [good, mem_filter, mem_powerset] using hT)
  by_cases hfull : T.card = m
  · exact Or.inl ⟨T, hTE, hfull, hfst, hsnd⟩
  right
  let L := A.filter (fun x => t ≤ (T.filter (fun e => e.1 = x)).card)
  let R := B.filter (fun y => t ≤ (T.filter (fun e => e.2 = y)).card)
  refine ⟨L ∪ R, union_subset_union (filter_subset _ _) (filter_subset _ _), ?_, ?_⟩
  · calc
      (L ∪ R).card * t ≤ (L.card + R.card) * t :=
        Nat.mul_le_mul_right _ (card_union_le _ _)
      _ = L.card * t + R.card * t := Nat.add_mul _ _ _
      _ ≤ T.card + T.card := Nat.add_le_add
        (saturated_card_mul_le T A Prod.fst t) (saturated_card_mul_le T B Prod.snd t)
      _ ≤ 2 * m := by omega
  · refine (card_le_card (t := T) ?_).trans hTm
    intro e he
    obtain ⟨heE, heL, heR⟩ := mem_filter.mp he
    obtain ⟨heA, heB⟩ := mem_product.mp (hE heE)
    by_contra heT
    have hL : (T.filter (fun d => d.1 = e.1)).card < t := lt_of_not_ge fun h =>
      heL (mem_union_left R (mem_filter.mpr ⟨heA, h⟩))
    have hR : (T.filter (fun d => d.2 = e.2)).card < t := lt_of_not_ge fun h =>
      heR (mem_union_right L (mem_filter.mpr ⟨heB, h⟩))
    have hcard := card_insert_of_notMem heT
    have hcan : insert e T ∈ good := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset heE hTE), by omega,
       fiber_bound_insert Prod.fst hfst hL, fiber_bound_insert Prod.snd hsnd hR⟩
    have h := hmax _ hcan
    omega

/-- Two chunks of at most `a` vertices retain at least a `1 / c²` share of the edges.
The argument only uses the size of the vertex type; no degree bound on `T` is needed. -/
theorem exists_dense_chunk {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset (V × V)) (a c : ℕ) (hn : Fintype.card V ≤ a * c) (hc : 0 < c) :
    ∃ X ⊆ (univ : Finset V), ∃ Y ⊆ (univ : Finset V),
      X.card ≤ a ∧ Y.card ≤ a ∧
      T.card ≤ (T.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card * c ^ 2 := by
  classical
  obtain ⟨ι : V ↪ Fin a × Fin c⟩ :=
    Function.Embedding.nonempty_of_card_le (α := V) (β := Fin a × Fin c) (by simpa using hn)
  let bucket (i : Fin c) := univ.filter (fun x : V => (ι x).2 = i)
  have hbucket (i : Fin c) : (bucket i).card ≤ a := by
    have h : (bucket i).card ≤ (univ : Finset (Fin a)).card :=
      card_le_card_of_injOn (fun x : V => (ι x).1) (fun _ _ => mem_univ _) (by
        intro x hx y hy hxy
        exact ι.injective (Prod.ext hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)))
    simpa using h
  let key (e : V × V) : Fin c × Fin c := ((ι e.1).2, (ι e.2).2)
  let fiber (k : Fin c × Fin c) := T.filter (fun e => key e = k)
  have hne : (univ : Finset (Fin c × Fin c)).Nonempty := ⟨(⟨0, hc⟩, ⟨0, hc⟩), mem_univ _⟩
  obtain ⟨k, _, hmax⟩ := exists_max_image univ (fun k => (fiber k).card) hne
  refine ⟨bucket k.1, subset_univ _, bucket k.2, subset_univ _, hbucket _, hbucket _, ?_⟩
  have hf : fiber k = T.filter (fun e => e.1 ∈ bucket k.1 ∧ e.2 ∈ bucket k.2) := by
    ext e
    simp [fiber, key, bucket, Prod.ext_iff]
  calc
    T.card = ∑ j : Fin c × Fin c, (fiber j).card :=
      card_eq_sum_card_fiberwise (f := key) (fun _ _ => mem_univ _)
    _ ≤ ∑ _j : Fin c × Fin c, (fiber k).card := sum_le_sum hmax
    _ = (fiber k).card * c ^ 2 := by simp [pow_two, Nat.mul_comm]
    _ = _ := by rw [hf]

end Erdos184.Semi
