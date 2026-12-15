import Submission.PermutationBudget.Rank
import Mathlib.Data.List.InsertIdx

/-! Counting failures before a marked label in a uniform finite order. -/

namespace BernoulliHalves
open scoped BigOperators
open List
variable {α : Type*} [DecidableEq α]
noncomputable section
open Classical

/-- The prefix strictly before a marker, or the entire list if it is absent. -/
def beforeList (a : α) (l : List α) : List α := l.take (l.idxOf a)

def before (a : α) (l : List α) : Finset α := (beforeList a l).toFinset

lemma mem_before {a z : α} {l : List α} : z ∈ before a l ↔ z ∈ l ∧ l.idxOf z < l.idxOf a := by
  change z ∈ (l.take (l.idxOf a)).toFinset ↔ _
  simp only [List.mem_toFinset]
  constructor
  · intro h
    have hm := List.mem_of_mem_take h
    exact ⟨hm, (List.mem_take_iff_idxOf_lt hm).mp h⟩
  · rintro ⟨hm, hi⟩
    exact (List.mem_take_iff_idxOf_lt hm).mpr hi

lemma before_insertMark {a : α} {l : List α} (ha : a ∉ l) {k : ℕ} (hk : k ≤ l.length) :
    beforeList a (l.take k ++ a :: l.drop k) = l.take k := by
  have hnot : a ∉ l.take k := fun h => ha (List.mem_of_mem_take h)
  simp [beforeList, List.idxOf_append_of_notMem hnot, List.length_take, hk]

lemma insertMark_mem_orders {a : α} {S : Finset α} (ha : a ∉ S)
    {l : List α} (hl : l ∈ orders S) (k : ℕ) : l.take k ++ a :: l.drop k ∈ orders (insert a S) := by
  obtain ⟨hn, hS⟩ := mem_orders.mp hl
  have hl' : a ∉ l := by simpa [← hS] using ha
  have hp : (l.take k ++ a :: l.drop k).Perm (a :: l) := by
    conv_rhs => rw [← List.take_append_drop k l]
    exact List.perm_middle
  refine mem_orders.mpr ⟨hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hl', hn⟩), ?_⟩
  rw [List.toFinset_eq_of_perm _ _ hp, List.toFinset_cons, hS]

lemma sum_marker {a : α} {S : Finset α} (ha : a ∉ S) (w : Finset α → ℕ) :
    (∑ l ∈ orders (insert a S), w (before a l)) =
      ∑ l ∈ orders S, ∑ k ∈ Finset.range (S.card + 1), w (l.take k).toFinset := by
  rw [← Finset.sum_product (orders S) (Finset.range (S.card + 1))
    (fun p : List α × ℕ => w (p.1.take p.2).toFinset)]
  symm
  refine Finset.sum_bij (fun p _ => p.1.take p.2 ++ a :: p.1.drop p.2) ?_ ?_ ?_ ?_
  · intro p hp
    exact insertMark_mem_orders ha (Finset.mem_product.mp hp).1 _
  · rintro ⟨l,k⟩ h1 ⟨l',k'⟩ h2 heq
    obtain ⟨hl, hk⟩ := Finset.mem_product.mp h1
    obtain ⟨hl', hk'⟩ := Finset.mem_product.mp h2
    have hkl : k ≤ l.length := by rw [length_of_mem_orders hl]; simpa using hk
    have hkl' : k' ≤ l'.length := by rw [length_of_mem_orders hl']; simpa using hk'
    have hn : a ∉ l := fun h => ha ((mem_orders.mp hl).2 ▸ List.mem_toFinset.mpr h)
    have hn' : a ∉ l' := by simpa using (show a ∉ l'.toFinset by rwa [(mem_orders.mp hl').2])
    have pref := congrArg (beforeList a) heq
    rw [before_insertMark hn hkl, before_insertMark hn' hkl'] at pref
    have kl := congrArg List.length pref
    simp [List.length_take, Nat.min_eq_left hkl, Nat.min_eq_left hkl'] at kl
    subst k'
    have suff : l.drop k = l'.drop k := by
      rw [pref] at heq
      exact (List.cons.inj (List.append_cancel_left heq)).2
    congr 1
    calc
      l = l.take k ++ l.drop k := (List.take_append_drop _ _).symm
      _ = l'.take k ++ l'.drop k := by rw [pref, suff]
      _ = l' := List.take_append_drop _ _
  · intro r hr
    obtain ⟨hn, ht⟩ := mem_orders.mp hr
    have hm : a ∈ r := by simp [← List.mem_toFinset, ht]
    obtain ⟨u,v, rfl⟩ := List.append_of_mem hm
    have hp : (u ++ a :: v).Perm (a :: (u ++ v)) := List.perm_middle
    have hnd := List.nodup_cons.mp (hp.nodup_iff.mp hn)
    have hu : (u ++ v).toFinset = S := by
      rw [List.toFinset_eq_of_perm _ _ hp, List.toFinset_cons] at ht
      have hnot : a ∉ (u ++ v).toFinset := by simpa using hnd.1
      ext x
      by_cases h : x = a
      · subst x; exact iff_of_false hnot ha
      · have hh := congrArg (fun s : Finset α => x ∈ s) ht
        simpa [h] using hh
    have ho : u ++ v ∈ orders S := mem_orders.mpr ⟨hnd.2, hu⟩
    refine ⟨(u ++ v, u.length), Finset.mem_product.mpr ⟨ho, ?_⟩, by simp⟩
    rw [← length_of_mem_orders ho]
    simp
  · rintro ⟨l,k⟩ h
    obtain ⟨hl, hk⟩ := Finset.mem_product.mp h
    have hkl : k ≤ l.length := by rw [length_of_mem_orders hl]; simpa using hk
    have hn : a ∉ l := by simpa using (show a ∉ l.toFinset by rwa [(mem_orders.mp hl).2])
    simp [before, before_insertMark hn hkl]

lemma charge_eq_marker {F : Finset α → Prop} (hF : Monotone F)
    {a : α} {S : Finset α} (ha : a ∉ S) :
    charge F S = ∑ l ∈ orders (insert a S), if F (before a l) then 0 else 1 := by
  rw [sum_marker ha (fun u => if F u then 0 else 1)]
  unfold charge
  apply Finset.sum_congr rfl
  intro l hl
  rw [← length_of_mem_orders hl]
  have eq : ∀ k ∈ Finset.range (l.length + 1),
      (if F (l.take k).toFinset then (0 : ℕ) else 1) = if k < hit F ∅ l then 1 else 0 := by
    intro k hk
    have hkl : k ≤ l.length := by simpa using hk
    have hf : F (l.take k).toFinset ↔ hit F ∅ l ≤ k := by
      simpa using (hit_le_iff hF (s := ∅) hkl).symm
    rw [hf]
    by_cases h : k < hit F ∅ l <;> simp [h, show (hit F ∅ l ≤ k ↔ ¬ k < hit F ∅ l) by omega]
  rw [Finset.sum_congr rfl eq, ← Finset.sum_filter]
  have hfil : (Finset.range (l.length + 1)).filter (· < hit F ∅ l) = Finset.range (hit F ∅ l) := by
    ext k
    have hb := hit_le F ∅ l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfil]
  simp

end
end BernoulliHalves
