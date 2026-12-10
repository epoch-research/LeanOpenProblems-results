import Submission.PLBase

/-! A local, two-ended switch of a path around a pivot vertex. -/

namespace Erdos184.PL

open scoped BigOperators

universe u
variable {V : Type u}

/-- The incident edge from the pivot to an optional neighbor. -/
private def spoke (u : V) (v : Option V) : Multiset (Sym2 V) :=
  (opts v).map (fun w => s(u,w))

@[simp] private theorem spoke_none (u : V) : spoke u none = 0 := rfl
@[simp] private theorem spoke_some (u v : V) : spoke u (some v) = {s(u,v)} := rfl

private theorem ledges_cons (u : V) (p : List V) :
    ledges (u :: p) = ledges p + spoke u p.head? := by
  cases p with
  | nil => simp [ledges]
  | cons x xs => exact add_comm _ _

/-- Both arms are written going outwards, so the left one is traversed backwards. -/
private theorem ledges_arms (u : V) (L R : List V) :
    ledges (L.reverse ++ u :: R) =
      (ledges L + ledges R) + (spoke u L.head? + spoke u R.head?) := by
  induction L generalizing u R with
  | nil => simp [ledges_cons, ledges]
  | cons x L ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, ih, ledges_cons,
      List.head?_cons, spoke_some, Sym2.eq_swap (a := x) (b := u)]
    ac_rfl

private theorem ledges_reverse (p : List V) : ledges p.reverse = ledges p := by
  cases p with
  | nil => rfl
  | cons x xs => rw [List.reverse_cons, ledges_arms, ledges_cons]; simp [ledges]

/-- The tip of an empty arm is the pivot. -/
private def tip (u : V) (L : List V) : V := L.getLast?.getD u

private theorem lends_arms (u : V) (L R : List V) :
    lends (L.reverse ++ u :: R) = {tip u L} + {tip u R} := by
  simp only [lends, tip, List.head?_append, List.head?_reverse, List.head?_cons,
    List.getLast?_append, List.getLast?_cons, Option.some_or]
  cases L.getLast? <;> rfl

private theorem spoke_reverse_head (u : V) (L : List V) (h : tip u L ≠ u) :
    spoke u L.reverse.head? = {s(u,tip u L)} := by
  rw [List.head?_reverse]
  cases e : L.getLast? <;> simp_all [tip]

/-- Slot `true` is the left arm and slot `false` is the right arm. -/
private def joinArms (u : V) (A : Bool → List V) := (A true).reverse ++ u :: A false

private theorem ledges_join (u : V) (A : Bool → List V) :
    ledges (joinArms u A) = (∑ b, ledges (A b)) + ∑ b, spoke u (A b).head? := by
  simpa only [joinArms, Fintype.sum_bool] using ledges_arms u (A true) (A false)

private theorem lends_join (u : V) (A : Bool → List V) :
    lends (joinArms u A) = ∑ b, ({tip u (A b)} : Multiset V) := by
  simpa only [joinArms, Fintype.sum_bool] using lends_arms u (A true) (A false)

private theorem valid_join_of_perm (u : V) {A A' : Bool → List V}
    (hp : valid (joinArms u A)) (h : ∀ b, (A' b).Perm (A b)) : valid (joinArms u A') := by
  refine ⟨by simp [joinArms], ?_⟩
  have hL : (A' true).reverse.Perm (A true).reverse := by simpa using h true
  exact (hL.append ((h false).cons u)).nodup_iff.mpr hp.2

/-- In a nodup path through the pivot, neither arm contains the pivot. -/
private theorem pivot_notMem_arm (u : V) (A : Bool → List V) (hp : valid (joinArms u A)) :
    ∀ b, u ∉ A b := by
  have h : (u :: ((A true).reverse ++ A false)).Nodup := List.perm_middle.nodup hp.2
  have hu := (List.nodup_cons.mp h).1
  simp only [List.mem_append, List.mem_reverse, not_or] at hu
  intro b
  cases b
  · exact hu.2
  · exact hu.1

/-- Replacing the entries in `B` exchanges their contributions to a sum. -/
private theorem exchange_sum {M : Type*} [AddCommMonoid M] (B : Finset Bool) (f g : Bool → M) :
    (∑ b, if b ∈ B then g b else f b) + (∑ b ∈ B, f b) =
      (∑ b, f b) + (∑ b ∈ B, g b) := by
  have expand (a : Bool → M) : (∑ b ∈ B, a b) = ∑ b, if b ∈ B then a b else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [expand f, expand g, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b ∈ B <;> simp [hb, add_comm]

/-- When the pivot is on the path, reverse exactly the flagged arms. -/
private theorem presentSwitch (u : V) (A : Bool → List V) (hp : valid (joinArms u A)) :
    Nonempty (SwitchData u (joinArms u A)) := by
  refine ⟨{ term := fun b => tip u (A b)
            old := fun b => (A b).head?
            end_eq := lends_join u A
            old_edges := ?_
            not_loop := ?_
            switch := ?_ }⟩
  · change (∑ b, spoke u (A b).head?) ≤ ledges _
    rw [ledges_join]
    exact le_add_self
  · intro b h
    exact pivot_notMem_arm u A hp b (List.mem_of_head? h)
  · intro B hmarked _
    let A' (b : Bool) := if b ∈ B then (A b).reverse else A b
    have hperm (b : Bool) : (A' b).Perm (A b) := by
      by_cases hb : b ∈ B <;> simp [A', hb]
    refine ⟨joinArms u A', valid_join_of_perm u hp hperm, ?_, ?_⟩
    · change ledges _ + (∑ b ∈ B, spoke u (A b).head?) =
        ledges _ + ∑ b ∈ B, ({s(u,tip u (A b))} : Multiset (Sym2 V))
      have hint (b : Bool) : ledges (A' b) = ledges (A b) := by
        by_cases hb : b ∈ B <;> simp [A', hb, ledges_reverse]
      have hspoke (b : Bool) : spoke u (A' b).head? =
          if b ∈ B then {s(u,tip u (A b))} else spoke u (A b).head? := by
        by_cases hb : b ∈ B
        · simpa only [A', if_pos hb] using spoke_reverse_head u (A b) (hmarked b hb)
        · simp [A', hb]
      simp only [ledges_join, hint, hspoke, add_assoc, exchange_sum]
    · have htip (b : Bool) : ({tip u (A' b)} : Multiset V) =
          if b ∈ B then {((A b).head?).getD u} else {tip u (A b)} := by
        by_cases hb : b ∈ B <;> simp [A', hb, tip]
      simp only [lends_join, htip, exchange_sum]

private theorem ledges_snoc (p : List V) (u : V) :
    ledges (p ++ [u]) = ledges p + spoke u p.getLast? := by
  simpa only [List.reverse_reverse, ledges_reverse, List.head?_reverse, List.head?_nil,
    ledges, spoke_none, add_zero] using ledges_arms u p.reverse []

private theorem small_flags : ∀ B : Finset Bool, B.card ≤ 1 →
    B = ∅ ∨ B = {true} ∨ B = {false} := by decide

/-- With the pivot off the path, a single flagged end can be extended by the pivot. -/
private theorem absentSwitch (u x : V) (xs : List V) (hp : valid (x :: xs)) (hu : u ∉ x :: xs) :
    Nonempty (SwitchData u (x :: xs)) := by
  let t (b : Bool) := if b then x else tip x xs
  have hpends : lends (x :: xs) = {x} + {tip x xs} := by
    simp [lends, tip, List.getLast?_cons, opts]
  have hn : (u :: x :: xs).Nodup := List.nodup_cons.mpr ⟨hu, hp.2⟩
  refine ⟨{ term := t
            old := fun _ => none
            end_eq := ?_
            old_edges := ?_
            not_loop := by simp
            switch := ?_ }⟩
  · simpa [Fintype.sum_bool, t] using hpends
  · simp [opts]
  · intro B _ hc
    have hc' : B.card ≤ 1 := by simpa using hc
    rcases small_flags B hc' with rfl | rfl | rfl
    · exact ⟨x :: xs, hp, by simp, by simp⟩
    · refine ⟨u :: x :: xs, ⟨by simp, hn⟩, ?_, ?_⟩
      · simp [t, opts, ledges_cons]
      · simp [t, lends, opts, tip, List.getLast?_cons, add_comm, Multiset.cons_swap]
    · refine ⟨(x :: xs) ++ [u], ⟨by simp, (List.perm_append_singleton u _).nodup_iff.mpr hn⟩,
        ?_, ?_⟩
      · rw [ledges_snoc]
        simp [t, opts, tip, List.getLast?_cons]
      · simp [t, lends, opts, tip, List.getLast?_cons, add_comm, Multiset.cons_swap]

/-- Every nonempty nodup path has a switch certificate at any pivot. -/
theorem hasSwitch : HasSwitch.{u} := by
  intro V u p hp
  by_cases h : u ∈ p
  · obtain ⟨L, R, rfl, _⟩ := List.eq_append_cons_of_mem h
    let A (b : Bool) := if b then L.reverse else R
    have ha : joinArms u A = L ++ u :: R := by simp [joinArms, A]
    rw [← ha] at hp ⊢
    exact presentSwitch u A hp
  · cases p with
    | nil => exact (hp.1 rfl).elim
    | cons x xs => exact absentSwitch u x xs hp h

end Erdos184.PL
