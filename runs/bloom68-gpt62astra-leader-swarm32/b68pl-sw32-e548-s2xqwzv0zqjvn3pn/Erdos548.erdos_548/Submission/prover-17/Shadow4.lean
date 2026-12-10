import FormalConjecturesUtil

/-! # First-hit costs of set families on a uniformly ordered finite palette

Disjoint composition is subadditive for the sum of first-hit costs. The coupling
is just a permutation involution: reverse the unused suffix at the first hit.
-/

namespace Erdos548.Shadow

open Finset

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- All orders on a finite set of labels. -/
def orders (s : Finset V) : Finset (List V) := s.toList.permutations.toFinset

@[simp] lemma mem_orders {s : Finset V} {l : List V} :
    l ∈ orders s ↔ l.Nodup ∧ l.toFinset = s := by
  simp only [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · exact fun hp => ⟨hp.nodup_iff.2 s.nodup_toList, (List.toFinset_eq_of_perm _ _ hp).trans s.toList_toFinset⟩
  · rintro ⟨hd, he⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hd s.nodup_toList (he.trans s.toList_toFinset.symm)

@[simp] lemma card_orders (s : Finset V) : (orders s).card = s.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, length_toList]

lemma length_of_mem_orders {s : Finset V} {l : List V} (h : l ∈ orders s) : l.length = s.card := by
  obtain ⟨hd,he⟩ := mem_orders.mp h
  rw [← he, List.toFinset_card_of_nodup hd]

private lemma exists_hit (F : Finset V → Prop) (l : List V) :
    ∃ i : ℕ, l.length < i ∨ F (l.take i).toFinset := ⟨l.length+1, Or.inl (by omega)⟩

/-- First successful prefix size of `l`, or `l.length+1` if none succeeds. -/
def tau (F : Finset V → Prop) (l : List V) : ℕ := by
  classical exact Nat.find (exists_hit F l)

lemma tau_spec (F : Finset V → Prop) (l : List V) :
    l.length < tau F l ∨ F (l.take (tau F l)).toFinset := by
  classical exact Nat.find_spec (exists_hit F l)

lemma tau_le {F : Finset V → Prop} {l : List V} {i : ℕ}
    (h : l.length < i ∨ F (l.take i).toFinset) : tau F l ≤ i := by
  classical exact Nat.find_min' (exists_hit F l) h

lemma tau_le_length_succ (F : Finset V → Prop) (l : List V) : tau F l ≤ l.length+1 :=
  tau_le (Or.inl (by omega))

lemma take_subset_take {l : List V} {i j : ℕ} (h : i ≤ j) : (l.take i).toFinset ⊆ (l.take j).toFinset := by
  intro a ha
  have he : (l.take j).take i = l.take i := by rw [List.take_take, min_eq_left h]
  rw [List.mem_toFinset, ← he] at ha
  exact List.mem_toFinset.mpr (List.mem_of_mem_take ha)

lemma lt_tau_iff {F : Finset V → Prop} {l : List V} {i : ℕ} (hF : Monotone F)
    (h : i ≤ l.length) : i < tau F l ↔ ¬F (l.take i).toFinset := by
  constructor
  · intro hi hf; exact (Nat.not_le.mpr hi) (tau_le (Or.inr hf))
  · intro hb
    by_contra! hh
    obtain hl|hf := tau_spec F l
    · omega
    · exact hb (hF (take_subset_take hh) hf)

/-- Integer numerator of the integrated shadow. The common denominator for `s`
 is `(s.card + 1)!`. -/
def cost (s : Finset V) (F : Finset V → Prop) : ℕ := ∑ l ∈ orders s, tau F l

lemma cost_eq_zero_of_empty (s : Finset V) {F : Finset V → Prop} (h : F ∅) : cost s F = 0 := by
  apply sum_eq_zero
  intro l _
  apply Nat.eq_zero_of_le_zero
  exact tau_le (Or.inr (by simpa using h))

@[simp] lemma cost_true (s : Finset V) : cost s (fun _ => True) = 0 := cost_eq_zero_of_empty s trivial

lemma cost_eq_factorial_of_bad (s : Finset V) {F : Finset V → Prop}
    (h : ∀ u ⊆ s, ¬ F u) : cost s F = (s.card+1).factorial := by
  have hd {l} (hl : l ∈ orders s) : tau F l = s.card+1 := by
    have hle := tau_le_length_succ F l
    have hs := tau_spec F l
    have he := length_of_mem_orders hl
    rcases hs with hh|hf
    · omega
    · exfalso
      refine h _ ?_ hf
      intro a ha
      rw [← (mem_orders.mp hl).2]
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha))
  rw [cost, sum_congr rfl (fun l hl => hd hl), sum_const, smul_eq_mul,
    card_orders, Nat.factorial_succ, Nat.mul_comm]

@[simp] lemma cost_false (s : Finset V) : cost s (fun _ => False) = (s.card+1).factorial :=
  cost_eq_factorial_of_bad s (fun _ _ => id)

/-- Reverse only the unseen suffix when `F` first succeeds. -/
def stoppedRev (F : Finset V → Prop) (l : List V) : List V :=
  l.take (tau F l) ++ (l.drop (tau F l)).reverse

lemma stoppedRev_perm (F : Finset V → Prop) (l : List V) : (stoppedRev F l).Perm l := by
  unfold stoppedRev
  conv_rhs => rw [← List.take_append_drop (tau F l) l]
  exact (List.reverse_perm _).append_left _

private lemma first_same (F : Finset V → Prop) (l : List V) {i} (hi : i ≤ tau F l) :
    (stoppedRev F l).take i = l.take i := by
  unfold stoppedRev
  by_cases hh : tau F l ≤ l.length
  · rw [List.take_append_of_le_length (by simpa [min_eq_left hh] using hi),
      List.take_take, min_eq_left hi]
  · simp [List.take_of_length_le (show l.length ≤ tau F l by omega),
      List.drop_eq_nil_of_le (show l.length ≤ tau F l by omega)]

lemma tau_stoppedRev (F : Finset V → Prop) (l : List V) : tau F (stoppedRev F l) = tau F l := by
  have len := (stoppedRev_perm F l).length_eq
  have upper : tau F (stoppedRev F l) ≤ tau F l := by
    apply tau_le
    rw [len, first_same F l le_rfl]
    exact tau_spec F l
  apply le_antisymm upper
  apply tau_le
  simpa [len, first_same F l upper] using tau_spec F (stoppedRev F l)

lemma stoppedRev_involutive (F : Finset V → Prop) : Function.Involutive (stoppedRev F) := by
  intro l
  rw [stoppedRev, tau_stoppedRev, first_same F l le_rfl]
  have hdrop : (stoppedRev F l).drop (tau F l) = (l.drop (tau F l)).reverse := by
    unfold stoppedRev
    by_cases hh : tau F l ≤ l.length
    · have hl : (l.take (tau F l)).length = tau F l := by simp [min_eq_left hh]
      conv_lhs => arg 1; rw [← hl]
      rw [List.drop_left]
    · simp [List.take_of_length_le (show l.length ≤ tau F l by omega),
        List.drop_eq_nil_of_le (show l.length ≤ tau F l by omega)]
  rw [hdrop, List.reverse_reverse, List.take_append_drop]

private lemma sum_rearrange (s : Finset V) (u : List V → List V) (hu : Function.Involutive u)
    (hperm : ∀ l, (u l).Perm l) (g : List V → ℕ) :
    (∑ l ∈ orders s, g (u l)) = ∑ l ∈ orders s, g l := by
  have hm l (hl : l ∈ orders s) : u l ∈ orders s := by
    rw [orders, List.mem_toFinset, List.mem_permutations] at hl ⊢
    exact (hperm l).trans hl
  apply sum_nbij' u u hm hm (fun a _ => hu a) (fun a _ => hu a)
  exact fun _ _ => rfl

/-- Product first-hit inequality for each individual permutation; sum using
the involutivity of the two order changes. No monotonicity hypothesis needed. -/
lemma tau_product_le {F G H : Finset V → Prop}
    (h : ∀ u v, Disjoint u v → F u → G v → H (u ∪ v)) (l : List V) (hl : l.Nodup) :
    tau H (stoppedRev F l) ≤ tau F l + tau G l.reverse := by
  let a := tau F l
  let b := tau G l.reverse
  change tau H (stoppedRev F l) ≤ a+b
  have len := (stoppedRev_perm F l).length_eq
  by_cases hab : a+b ≤ l.length
  · have ha : a ≤ l.length := by omega
    have hb : b ≤ (l.drop a).reverse.length := by simp; omega
    have hea : (l.take a).length = a := by simp [min_eq_left ha]
    have hf : F (l.take a).toFinset := (tau_spec F l).resolve_left (by change ¬l.length < a; omega)
    have hg : G (l.reverse.take b).toFinset := (tau_spec G l.reverse).resolve_left (by change ¬_ < b; simp; omega)
    have hga : (l.drop a).reverse.take b = l.reverse.take b := by
      conv_rhs => rw [← List.take_append_drop a l, List.reverse_append]
      rw [List.take_append_of_le_length hb]
    have hn : (l.take a ++ l.drop a).Nodup := by simpa using hl
    have hdis : Disjoint (l.take a).toFinset (l.reverse.take b).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rw [List.mem_toFinset] at hx
      rw [← hga, List.mem_toFinset] at hy
      exact (List.nodup_append.mp hn).2.2 x hx x
        (List.mem_reverse.mp (List.mem_of_mem_take hy)) rfl
    have he : ((stoppedRev F l).take (a+b)).toFinset = (l.take a).toFinset ∪ (l.reverse.take b).toFinset := by
      unfold stoppedRev
      change ((l.take a ++ (l.drop a).reverse).take (a+b)).toFinset = _
      rw [List.take_append, hea, List.take_of_length_le (by omega : (l.take a).length ≤ a+b),
        show a+b-a=b by omega, hga, List.toFinset_append]
    exact tau_le (Or.inr (he.symm ▸ h _ _ hdis hf hg))
  · have upper := tau_le_length_succ H (stoppedRev F l)
    omega

/-- The integrated shadow cost of disjoint composition is subadditive. -/
lemma cost_product_le (s : Finset V) {F G H : Finset V → Prop}
    (h : ∀ u v, Disjoint u v → F u → G v → H (u ∪ v)) :
    cost s H ≤ cost s F + cost s G := by
  unfold cost
  rw [← sum_rearrange s (stoppedRev F) (stoppedRev_involutive F) (stoppedRev_perm F) (tau H),
    ← sum_rearrange s List.reverse List.reverse_reverse List.reverse_perm (tau G), ← sum_add_distrib]
  exact sum_le_sum (fun l hl => tau_product_le h l (mem_orders.mp hl).1)

end
end Erdos548.Shadow
