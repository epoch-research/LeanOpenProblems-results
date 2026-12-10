import Submission.StocksPacking

/-! # Weak-pair obstacles and the strong-pair graph

Use the packing in the increasing orientation for each unordered pair. Only
weak pairs enter the two unions. A surviving bridge witnesses reachability
in the symmetric graph, in either orientation.
-/

namespace EG184.Local.StocksBuild

variable {t : ℕ} {A S : Finset ℕ} {E : Edges}

private noncomputable def weak (C : Classes t A S E) : Finset (ℕ × ℕ) :=
  ((Finset.range (t^2)) ×ˢ (Finset.range (t^2))).filter fun q =>
    q.1 < q.2 ∧ (raw C q.1 q.2).card < t^1025

noncomputable def marked (C : Classes t A S E) : Finset ℕ :=
  C.hubs ∪ (weak C).biUnion fun q => saturated t A (raw C q.1 q.2)

noncomputable def fringe (C : Classes t A S E) : Edges :=
  (weak C).biUnion fun q => used (raw C q.1 q.2)

private lemma weak_card (C : Classes t A S E) : (weak C).card ≤ t^4 := by
  refine (Finset.card_filter_le ..).trans ?_
  rw [Finset.card_product, Finset.card_range, ← pow_add]

lemma marked_hubs (C : Classes t A S E) : C.hubs ⊆ marked C := Finset.subset_union_left

lemma marked_sub (C : Classes t A S E) (hSA : S ⊆ A) : marked C ⊆ A :=
  Finset.union_subset (C.hubs_sub.trans hSA) (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..)

lemma fringe_sub (C : Classes t A S E) (hSA : S ⊆ A) : fringe C ⊆ E :=
  Finset.biUnion_subset.mpr fun q _ => (raw_packed C q.1 q.2).used_sub hSA

lemma marked_card (C : Classes t A S E) (ht : 2 ≤ t) (hSA : S ⊆ A) :
    (marked C).card ≤ t^130 := by
  have ht' : 0 < t := by omega
  have hs := Finset.card_biUnion_le_card_mul (weak C) (fun q => saturated t A (raw C q.1 q.2))
    (t^95*3) (fun q _ => (raw_packed C q.1 q.2).saturated_card ht' hSA)
  calc
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ t^60 + (weak C).card * (t^95*3) := Nat.add_le_add C.hubs_card hs
    _ ≤ t^60 + t^4 * (t^95*3) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (weak_card C)) _
    _ = t^60 + t^99 * 3 := by rw [← Nat.mul_assoc, ← pow_add]
    _ ≤ t^99 + t^99 * 3 := Nat.add_le_add_right (Nat.pow_le_pow_right ht' (by decide : 60 ≤ 99)) _
    _ = t^99 * 4 := by omega
    _ ≤ t^99 * t^31 := Nat.mul_le_mul_left _ ((show 4 ≤ 2^31 by decide).trans (Nat.pow_le_pow_left ht _))
    _ = t^130 := (pow_add t 99 31).symm

lemma fringe_card (C : Classes t A S E) (ht : 2 ≤ t) : (fringe C).card ≤ t^1030 := by
  calc
    _ ≤ (weak C).card * (t^1025 * 2) := Finset.card_biUnion_le_card_mul _ _ _
      (fun q _ => (raw_packed C q.1 q.2).used_card)
    _ ≤ t^4 * (t^1025 * 2) := Nat.mul_le_mul_right _ (weak_card C)
    _ = t^1029 * 2 := by rw [← Nat.mul_assoc, ← pow_add]
    _ ≤ t^1029 * t := Nat.mul_le_mul_left _ ht
    _ = t^1030 := by rw [← pow_succ t 1029]

/-- Full in the canonical increasing orientation. -/
private def Rising (C : Classes t A S E) (i j : ℕ) : Prop :=
  i < j ∧ j < t^2 ∧ t^1025 ≤ (raw C i j).card

def graph (C : Classes t A S E) : SimpleGraph ℕ where
  Adj i j := Rising C i j ∨ Rising C j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => h.elim (fun h => (lt_irrefl i) h.1) (fun h => (lt_irrefl i) h.1)⟩

noncomputable def bank (C : Classes t A S E) (i j : ℕ) : Finset Word :=
  if i < j then raw C i j else reversed (raw C j i)

lemma link_lt {C : Classes t A S E} {i j : ℕ} (h : (graph C).Adj i j) : i < t^2 ∧ j < t^2 := by
  rcases h with h | h
  · exact ⟨h.1.trans h.2.1, h.2.1⟩
  · exact ⟨h.2.1, h.1.trans h.2.1⟩

lemma bank_ok {C : Classes t A S E} {i j : ℕ} (hSA : S ⊆ A) (h : (graph C).Adj i j) :
    StockOK t A S E C i j (bank C i j) := by
  rcases h with h | h
  · rw [bank, if_pos h.1]; exact (raw_packed C i j).ok hSA h.2.2
  · rw [bank, if_neg h.1.asymm]
    exact (raw_packed C j i).reverse.ok hSA (by rw [card_reversed]; exact h.2.2)

/-- For a weak pair the entire local obstacle is included in the global one.
Thus a bridge outside the latter cannot have a weak pair of ends. -/
private lemma rising_of_clean {C : Classes t A S E} {i j : ℕ} {w : Word} (hSA : S ⊆ A)
    (hij : i < j) (hj : j < t^2) (hw : Bridge C i j w)
    (hm : ∀ z ∈ w, z ∉ marked C) (hf : Disjoint (edgeSet w) (fringe C)) : Rising C i j := by
  refine ⟨hij, hj, ?_⟩
  by_contra! hweak
  have hq : (i,j) ∈ weak C := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hij.trans hj), Finset.mem_range.mpr hj⟩, hij, hweak⟩
  have hM : saturated t A (raw C i j) ⊆ marked C := by
    intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i,j), hq, hz⟩)
  have hF : used (raw C i j) ⊆ fringe C := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨(i,j), hq, he⟩
  exact hweak.not_ge (full_of_fresh hSA hw (fun z hz hs => hm z hz (hM hs)) (hf.mono_right hF))

lemma reach_of_clean {C : Classes t A S E} {i j : ℕ} {w : Word} (hSA : S ⊆ A)
    (hi : i < t^2) (hj : j < t^2) (hw : Bridge C i j w)
    (hm : ∀ z ∈ w, z ∉ marked C) (hf : Disjoint (edgeSet w) (fringe C)) : (graph C).Reachable i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (show (graph C).Adj i j from .inl (rising_of_clean hSA hlt hj hw hm hf)).reachable
  · exact .rfl
  · exact (show (graph C).Adj i j from .inr (rising_of_clean hSA hgt hi hw.reverse
      (fun z hz => hm z (List.mem_reverse.mp hz)) (by rwa [hw.edges_reverse]))).reachable

end EG184.Local.StocksBuild
