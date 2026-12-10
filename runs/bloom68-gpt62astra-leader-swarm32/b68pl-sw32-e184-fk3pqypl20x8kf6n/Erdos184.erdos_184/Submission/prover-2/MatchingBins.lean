import FormalConjecturesUtil

/-! # Bounded-size matching partitions for finite families of small supports -/

namespace Erdos184
namespace MatchingBins

open Finset

open scoped Classical in
/-- A finite family of items with support size at most `k` and point loads at most `d` can
be binned into groups of up to `L` items with pairwise disjoint supports.  The number of bins
is at most `k*d + A.card/L + 1`. Neither the ambient item nor vertex type need be finite. -/
theorem exists_coloring {ι V : Type*} (A : Finset ι) (supp : ι → Finset V)
    {k d L : ℕ} (hL : 0 < L) (hsize : ∀ i ∈ A, (supp i).card ≤ k)
    (hload : ∀ v : V, (A.filter fun i ↦ v ∈ supp i).card ≤ d) :
    ∃ f : ι → Fin (k * d + A.card / L + 1),
      (∀ j, (A.filter fun i ↦ f i = j).card ≤ L) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → f i = f j → Disjoint (supp i) (supp j)) := by
  classical
  let C := Fin (k * d + A.card / L + 1)
  suffices h : ∀ s : Finset ι, s ⊆ A → ∃ f : ι → C,
      (∀ j, (s.filter fun i ↦ f i = j).card ≤ L) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = f j → Disjoint (supp i) (supp j)) by
    exact h A fun _ h ↦ h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩, fun _ ↦ Nat.zero_le _, by simp⟩
  | @insert x s hx ih =>
    intro hsub
    obtain ⟨hxa, hs⟩ := insert_subset_iff.mp hsub
    obtain ⟨f, hcap, hdis⟩ := ih hs
    let full : Finset C := univ.filter fun j ↦ L ≤ (s.filter fun i ↦ f i = j).card
    let conflicts : Finset ι := (supp x).biUnion fun v ↦ A.filter fun i ↦ v ∈ supp i
    have hfull : full.card ≤ A.card / L := by
      apply (Nat.le_div_iff_mul_le hL).mpr
      calc full.card * L = ∑ _ ∈ full, L := by simp
           _ ≤ ∑ j ∈ full, (s.filter fun i ↦ f i = j).card := by
             apply sum_le_sum
             exact fun _ hj ↦ (mem_filter.mp hj).2
           _ = (s.filter (fun i ↦ f i ∈ full)).card := sum_card_fiberwise_eq_card_filter ..
           _ ≤ s.card := card_filter_le ..
           _ ≤ A.card := card_le_card hs
    have hconf : conflicts.card ≤ k * d :=
      calc conflicts.card ≤ ∑ v ∈ supp x, (A.filter fun i ↦ v ∈ supp i).card := card_biUnion_le
           _ ≤ ∑ _ ∈ supp x, d := sum_le_sum fun v _ ↦ hload v
           _ = (supp x).card * d := by simp
           _ ≤ k * d := Nat.mul_le_mul_right _ (hsize x hxa)
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card
      (s := (conflicts.image f) ∪ full) (t := (univ : Finset C)) (by
        have h1 := card_union_le (conflicts.image f) full
        have h2 : (conflicts.image f).card ≤ conflicts.card := card_image_le
        simp only [card_univ, C, Fintype.card_fin]; omega)
    have hzfull : z ∉ full := fun h ↦ hz (mem_union_right _ h)
    have hzconf : z ∉ conflicts.image f := fun h ↦ hz (mem_union_left _ h)
    let g : ι → C := Function.update f x z
    have hgs {j : ι} (hj : j ∈ s) : g j = f j := by
      exact Function.update_of_ne (ne_of_mem_of_not_mem hj hx) ..
    have hgx : g x = z := Function.update_self ..
    have hdisx (j : ι) (hj : j ∈ s) (hc : f j = z) : Disjoint (supp x) (supp j) := by
      apply disjoint_left.mpr
      intro v hv hvj
      apply hzconf
      apply mem_image.mpr
      exact ⟨j, mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hs hj, hvj⟩⟩, hc⟩
    refine ⟨g, ?_, ?_⟩
    · intro j
      have hfilter : s.filter (fun i ↦ g i = j) = s.filter (fun i ↦ f i = j) :=
        filter_congr fun _ hi ↦ by rw [hgs hi]
      rw [filter_insert, hgx, hfilter]
      by_cases h : z = j
      · subst j
        rw [if_pos rfl, card_insert_of_notMem (fun ht ↦ hx (mem_filter.mp ht).1)]
        have : ¬ L ≤ (s.filter fun i ↦ f i = z).card := fun hz' ↦
          hzfull (mem_filter.mpr ⟨mem_univ _, hz'⟩)
        omega
      · exact (if_neg h ▸ hcap j)
    · intro i hi j hj hij hc
      by_cases hi' : i = x
      · subst i
        have hjs := (mem_insert.mp hj).resolve_left hij.symm
        rw [hgx, hgs hjs] at hc; exact hdisx j hjs hc.symm
      · have his := (mem_insert.mp hi).resolve_left hi'
        by_cases hj' : j = x
        · subst j
          rw [hgs his, hgx] at hc; exact (hdisx i his hc).symm
        · have hjs := (mem_insert.mp hj).resolve_left hj'
          rw [hgs his, hgs hjs] at hc; exact hdis i his j hjs hij hc

end MatchingBins
end Erdos184
