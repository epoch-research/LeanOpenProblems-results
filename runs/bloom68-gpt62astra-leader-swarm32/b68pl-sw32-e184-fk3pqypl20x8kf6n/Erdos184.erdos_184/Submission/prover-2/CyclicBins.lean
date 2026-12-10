import Submission.MatchingBins

/-! # Cyclic schedules and route demand bounds for a coloring of items into bins -/

namespace Erdos184.MatchingBins

open Finset
open scoped Classical

variable {I J V : Type*} [Fintype I]

/-- Item indices in a given bin. -/
noncomputable def fiber (f : I → J) (b : J) : Finset I := univ.filter (f · = b)

/-- Size of a bin. -/
noncomputable def size (f : I → J) (b : J) : ℕ := Fintype.card {i : I // f i = b}

lemma size_eq (f : I → J) (b : J) : size f b = (fiber f b).card := by
  classical
  exact Fintype.card_subtype (f · = b)

/-- Numbered slots in the bins form another presentation of the item type. -/
noncomputable def slots (f : I → J) : ((b : J) × Fin (size f b)) ≃ I :=
  (Equiv.sigmaCongrRight (fun b ↦ (Fintype.equivFin {i : I // f i = b}).symm)).trans
    (Equiv.sigmaFiberEquiv f)

lemma slots_label (f : I → J) (b : J) (a : Fin (size f b)) :
    f (slots f ⟨b, a⟩) = b := ((Fintype.equivFin {i : I // f i = b}).symm a).2

/-- Permute all items by moving one slot to the right within each bin. -/
noncomputable def next (f : I → J) : Equiv.Perm I :=
  ((slots f).symm.trans (Equiv.sigmaCongrRight (fun b : J ↦ finRotate (size f b)))).trans (slots f)

@[simp] lemma next_slots (f : I → J) (b : J) (a : Fin (size f b)) :
    next f (slots f ⟨b,a⟩) = slots f ⟨b, finRotate _ a⟩ := by
  simp [next]

lemma next_label (f : I → J) (i : I) : f (next f i) = f i := by
  obtain ⟨⟨b,a⟩,rfl⟩ := (slots f).surjective i
  simp only [next_slots, slots_label]

/-- All vertices occupied by items in a given bin. -/
noncomputable def occupied (f : I → J) (supp : I → Finset V) (b : J) : Finset V :=
  (fiber f b).biUnion supp

lemma mem_occupied (f : I → J) (supp : I → Finset V) {i : I} {x : V} (hx : x ∈ supp i) :
    x ∈ occupied f supp (f i) := by
  classical
  exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, hx⟩

lemma occupied_card_le (f : I → J) (supp : I → Finset V) {k L : ℕ}
    (hsupp : ∀ i, (supp i).card ≤ k) (hcap : ∀ b, (fiber f b).card ≤ L) (b : J) :
    (occupied f supp b).card ≤ L*k := by
  classical
  calc (occupied f supp b).card ≤ ∑ i ∈ fiber f b, (supp i).card := card_biUnion_le
       _ ≤ ∑ _ ∈ fiber f b, k := sum_le_sum fun i _ ↦ hsupp i
       _ = (fiber f b).card*k := by simp
       _ ≤ L*k := Nat.mul_le_mul_right _ (hcap b)

/-- Demand `i` connects `r i` to `l (next f i)`, always within one bin. These two
vertices are distinct if each item has distinct ends and different items in its bin are disjoint. -/
lemma demand_ne (f : I → J) (supp : I → Finset V) (l r : I → V)
    (hseg : ∀ i, l i ≠ r i) (hl : ∀ i, l i ∈ supp i) (hr : ∀ i, r i ∈ supp i)
    (hdis : ∀ i j, i ≠ j → f i = f j → Disjoint (supp i) (supp j)) (i : I) :
    r i ≠ l (next f i) := by
  classical
  by_cases h : i = next f i
  · rw [← h]; exact (hseg i).symm
  · intro hh
    have hd := disjoint_left.mp (hdis i _ h (next_label f i).symm) (hr i)
    exact hd (hh ▸ hl _)

/-- A target/source load bound for the ORIGINAL items is preserved when the targets are
cycled within each bin. -/
lemma endpoint_load_eq (f : I → J) (l r : I → V) (v : V) :
    (univ.filter fun i ↦ r i = v).card + (univ.filter fun i ↦ l (next f i) = v).card =
    (univ.filter fun i ↦ l i = v).card + (univ.filter fun i ↦ r i = v).card := by
  classical
  have hh : (univ.filter fun i ↦ l (next f i) = v).card =
      (univ.filter fun i ↦ l i = v).card := by
    apply card_bij (fun i _ ↦ next f i)
    · exact fun _ hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · exact fun a _ b _ h ↦ (next f).injective h
    · intro b hb
      obtain ⟨a,rfl⟩ := (next f).surjective b
      exact ⟨a, mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩
  rw [hh, Nat.add_comm]

lemma endpoint_load_le (f : I → J) (supp : I → Finset V) (l r : I → V) {d : ℕ}
    (hseg : ∀ i, l i ≠ r i) (hl : ∀ i, l i ∈ supp i) (hr : ∀ i, r i ∈ supp i)
    (hload : ∀ v, (univ.filter fun i ↦ v ∈ supp i).card ≤ d) (v : V) :
    (univ.filter fun i ↦ r i = v).card + (univ.filter fun i ↦ l (next f i) = v).card ≤ d := by
  classical
  rw [endpoint_load_eq]
  have ha : Disjoint (univ.filter fun i ↦ l i = v) (univ.filter fun i ↦ r i = v) := by
    apply disjoint_left.mpr
    intro i hi hi'
    exact hseg i ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm)
  rw [← card_union_of_disjoint ha]
  apply le_trans (card_le_card ?_) (hload v)
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hi with h|h
  · rw [← (mem_filter.mp h).2]; exact hl i
  · rw [← (mem_filter.mp h).2]; exact hr i

/-- Bounded cyclic coloring, specialized to a finite index type (all items present). -/
theorem exists_batches (supp : I → Finset V) {k d L : ℕ} (hL : 0 < L)
    (hsize : ∀ i, (supp i).card ≤ k)
    (hload : ∀ v, (univ.filter fun i ↦ v ∈ supp i).card ≤ d) :
    ∃ f : I → Fin (k*d + Fintype.card I / L + 1),
      (∀ b, size f b ≤ L) ∧ (∀ b, (occupied f supp b).card ≤ L*k) ∧
      ∀ i j, i ≠ j → f i = f j → Disjoint (supp i) (supp j) := by
  classical
  obtain ⟨f,hcap,hdis⟩ := exists_coloring (A := univ) supp hL (fun i _ ↦ hsize i) hload
  change I → Fin (k*d + Fintype.card I / L + 1) at f
  have hc : ∀ b, (fiber f b).card ≤ L := by
    intro b
    convert! hcap b using 1
    congr 1
    ext i
    simp only [fiber, mem_filter, mem_univ, true_and]; rfl
  refine ⟨f, fun b ↦ (size_eq f b).symm ▸ hc b,
      occupied_card_le f supp hsize hc, ?_⟩
  exact fun i j ↦ hdis i (mem_univ _) j (mem_univ _)

lemma rot_cast {m n : ℕ} (h : m = n) (i : Fin m) :
    finRotate n (finCongr h i) = finCongr h (finRotate m i) := by subst n; rfl

/-- Number the contents of a nonempty bin cyclically; `next` becomes `finRotate`. -/
lemma slotEnum (f : I → J) (b : Set.range f) :
    ∃ n, ∃ e : Fin (n+1) ≃ {i : I // f i = b.val},
        ∀ j, next f (e j).val = (e (finRotate _ j)).val := by
  classical
  obtain ⟨i,hi⟩ := b.prop
  have hpos : size f b.val ≠ 0 := (Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩).ne'
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let e := ((finCongr hn).symm).trans (Fintype.equivFin {i : I // f i = b.val}).symm
  refine ⟨n,e,?_⟩
  intro j
  change next f (slots f ⟨b.val, finCongr hn.symm j⟩) =
    slots f ⟨b.val,finCongr hn.symm (finRotate _ j)⟩
  rw [next_slots,rot_cast]

end Erdos184.MatchingBins
