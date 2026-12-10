import Submission.QueueDefs

/-! ## The port added by attaching a leaf -/

noncomputable section
open scoped Classical BigOperators

namespace Queue548
open SimpleGraph
variable {A : Type*} [Fintype A] {T : SimpleGraph A}

abbrev Slot {B : Type*} (S : SimpleGraph B) := (p : B) × Fin (slots S p)

omit [Fintype A] in
private theorem ncard_pruned_neighbors (v : A) (p : ({v}ᶜ : Set A)) :
    ((T.induce {v}ᶜ).neighborSet p).ncard = (T.neighborSet p \ {v}).ncard := by
  rw [T.neighborSet_induce, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.image_preimage_eq_inter_range, Subtype.range_coe]
  rfl

omit [Fintype A] in
private theorem leaf_slots {v w : A} (adj : T.Adj v w) (hu : ∀ a, T.Adj v a → a=w) :
    slots T v = 0 := by
  have h : T.neighborSet v = {w} := by
    ext a
    exact ⟨hu a, fun e ↦ (show a = w from e).symm ▸ adj⟩
  simp [slots,h]

private theorem pruned_slots {v w : A} (ht : T.IsTree) (h3 : 3 ≤ Fintype.card A)
    (adj : T.Adj v w) (hu : ∀ a, T.Adj v a → a=w) (p : ({v}ᶜ : Set A)) :
    slots (T.induce {v}ᶜ) p + (if (p : A) = w then 1 else 0) = slots T p := by
  classical
  let S := T.induce {v}ᶜ
  have hdeg : T.degree v = 1 := T.degree_eq_one_iff_existsUnique_adj.mpr ⟨w, adj, hu⟩
  have hconn : S.Connected := ht.connected.induce_compl_singleton_of_degree_eq_one hdeg
  have : Nontrivial ({v}ᶜ : Set A) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set A)]; omega)
  have hpos := hconn.preconnected.minDegree_pos_of_nontrivial.trans_le (S.minDegree_le_degree p)
  rw [← S.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hpos
  change 0 < ((T.induce {v}ᶜ).neighborSet p).ncard at hpos
  unfold slots
  rw [ncard_pruned_neighbors] at hpos ⊢
  by_cases hp : (p : A) = w
  · have hadj : v ∈ T.neighborSet p := hp.symm ▸ adj.symm
    have h := Set.ncard_sdiff_singleton_add_one hadj
    simp only [if_pos hp]
    omega
  · have hv : v ∉ T.neighborSet p := fun h ↦ hp (hu _ (show T.Adj _ _ from h).symm)
    have h : T.neighborSet p \ {v} = T.neighborSet p := by
      ext a; exact ⟨And.left, fun ha ↦ ⟨ha, fun e ↦ hv ((show a = v from e) ▸ ha)⟩⟩
    simp [h,hp]

private theorem nslots_fiber {B : Type*} [Fintype B] {S : SimpleGraph B} (p : B) :
    Fintype.card {s : Slot S // s.1 = p} = slots S p := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
  calc
    _ = ∑ x : B, (if x = p then slots S x else 0) := Finset.sum_congr rfl (by
      intro x _
      split_ifs with e <;> simp [e])
    _ = _ := by simp

/-- A pruned tree has all original slots but one; the omitted slot belongs to the leaf's neighbor. -/
theorem exists_stepSlots {v w : A} (ht : T.IsTree) (h3 : 3 ≤ Fintype.card A)
    (adj : T.Adj v w) (hu : ∀ a, T.Adj v a → a=w) :
    ∃ e : Option (Slot (T.induce {v}ᶜ)) ≃ Slot T, (e none).1=w ∧
      ∀ s, (e (some s)).1=(s.1 : A) := by
  classical
  let S := T.induce {v}ᶜ
  let own : Option (Slot S) → A := fun o ↦ o.elim w (fun s ↦ (s.1 : A))
  have hc (a : A) : Fintype.card {o : Option (Slot S) // own o = a} = slots T a := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_option]
    change (if w = a then 1 else 0) + (∑ q : Slot S, if (q.1 : A) = a then 1 else 0) = _
    rw [Fintype.sum_sigma]
    have hsum (x : ({v}ᶜ : Set A)) :
        (∑ _ : Fin (slots S x), (if (x : A) = a then 1 else 0)) =
          (if (x : A) = a then slots S x else 0) := by split_ifs <;> simp
    simp_rw [hsum]
    by_cases ha : a = v
    · subst a
      have hz (x : ({v}ᶜ : Set A)) : (x : A) ≠ v := x.property
      simp [hz, leaf_slots adj hu, adj.ne.symm]
    · let a' : ({v}ᶜ : Set A) := ⟨a,ha⟩
      have hh (x : ({v}ᶜ : Set A)) : (x : A) = a ↔ x = a' := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      simp_rw [hh]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), add_comm]
      simpa only [S, a', eq_comm (a := w)] using pruned_slots ht h3 adj hu a'
  let fiber (a : A) : {o : Option (Slot S) // own o = a} ≃ {s : Slot T // s.1 = a} :=
    Fintype.equivOfCardEq <| (hc a).trans (nslots_fiber a).symm
  exact ⟨Equiv.ofFiberEquiv fiber, Equiv.ofFiberEquiv_map _ _, fun _ ↦ Equiv.ofFiberEquiv_map _ _⟩

end Queue548
