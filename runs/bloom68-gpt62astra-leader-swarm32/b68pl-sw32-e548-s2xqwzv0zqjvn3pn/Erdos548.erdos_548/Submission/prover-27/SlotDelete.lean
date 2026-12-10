import FormalConjecturesUtil

/-! # Inserting the distinguished symbol in each cut of an order -/

open scoped BigOperators
namespace Erdos548.SlotDelete

variable {V β : Type*} [DecidableEq V]

noncomputable def orders (A : Finset V) : Finset (List V) := A.toList.permutations.toFinset

def before (z : V) (l : List V) : Finset V := (l.take (l.idxOf z)).toFinset

theorem mem_orders {A : Finset V} {l : List V} : l ∈ orders A ↔ l.Nodup ∧ l.toFinset = A := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.mpr A.nodup_toList, Finset.ext fun x => by simpa using hp.mem_iff (a := x)⟩
  · rintro ⟨hn, hA⟩
    apply (List.perm_ext_iff_of_nodup hn A.nodup_toList).mpr
    intro x
    simpa using (Finset.ext_iff.mp hA x)

@[simp] theorem card_orders (A : Finset V) : (orders A).card = A.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ A.nodup_toList)]
  simp [List.length_permutations]

theorem length_of_mem_orders {A : Finset V} {l : List V} (h : l ∈ orders A) : l.length = A.card := by
  obtain ⟨hn, he⟩ := mem_orders.mp h
  rw [← he, List.toFinset_card_of_nodup hn]

private theorem sum_aux [AddCommMonoid β] (l : List V) (z : V) (hz : z ∉ l) (f : Finset V → β) :
    ((l.permutations'Aux z).map (fun p => f (before z p))).sum =
      ∑ i ∈ Finset.range (l.length+1), f (l.take i).toFinset := by
  induction l generalizing f with
  | nil => simp [List.permutations'Aux, before]
  | cons x l ih =>
    have hxl : x ≠ z := fun h => hz (by simp [h])
    have hz' : z ∉ l := fun h => hz (List.mem_cons_of_mem _ h)
    rw [Finset.sum_range_succ']
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons,
      List.take_succ_cons, List.toFinset_cons, List.take_zero, List.toFinset_nil]
    have he : (fun p => f (before z p)) ∘ List.cons x = fun p => f (insert x (before z p)) := by
      funext p; simp [before, List.idxOf_cons_ne _ hxl]
    rw [he, ih hz' (fun A => f (insert x A))]
    simp [before, add_comm]

private theorem sum_flatMap_map [AddCommMonoid β] {α γ : Type*} (S : List α) (g : α → List γ)
    (f : γ → β) : ((S.flatMap g).map f).sum = (S.map (fun x => ((g x).map f).sum)).sum := by
  induction S with
  | nil => simp
  | cons x S ih => simp [ih]

/-- The total score of the set before `z` among permutations of `A` is the total score of
all possible cuts of all permutations of the `z`-deleted set. -/
theorem sum_before [AddCommMonoid β] (A : Finset V) (z : V) (hz : z ∈ A) (f : Finset V → β) :
    ∑ l ∈ orders A, f (before z l) =
      ∑ l ∈ orders (A.erase z), ∑ i ∈ Finset.range (l.length+1), f (l.take i).toFinset := by
  let t := (A.erase z).toList
  have hn : (z :: t).Nodup := List.nodup_cons.mpr ⟨by simp [t], (A.erase z).nodup_toList⟩
  have hp : A.toList.Perm (z :: t) := by
    apply (List.perm_ext_iff_of_nodup A.nodup_toList hn).mpr
    intro x
    by_cases h : x = z <;> simp_all [t, Finset.mem_erase]
  simp only [orders, List.sum_toFinset _ (List.nodup_permutations _ (Finset.nodup_toList _))]
  have hh := (hp.permutations.trans (List.permutations_perm_permutations' _)).map (fun p => f (before z p))
  rw [hh.sum_eq]
  change (((t.permutations'.flatMap (List.permutations'Aux z)).map _).sum) = _
  rw [sum_flatMap_map]
  have h2 := (List.permutations_perm_permutations' t).map (fun (l : List V) => ∑ i ∈ Finset.range (l.length + 1), f (l.take i).toFinset)
  rw [h2.sum_eq]
  congr 1
  apply List.map_congr_left
  intro l hl
  apply sum_aux
  have hp' := List.mem_permutations'.mp hl
  simp [hp'.mem_iff, t]

end Erdos548.SlotDelete
