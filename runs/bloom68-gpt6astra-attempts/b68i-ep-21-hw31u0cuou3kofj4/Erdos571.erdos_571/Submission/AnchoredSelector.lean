import Submission.AnchoredUpperTools

/-! Constant-loss selection of compatible paths, including the zero-interior
case. Endpoint pairs are tokens in a separate summand from interior vertices. -/
open scoped BigOperators
open SimpleGraph Finset PathCounting PathCleaning

namespace AnchoredUpper

section Selector
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (L : ℕ → ℕ) (k : ℕ)

abbrev mid (p : Fin (k+2+1) → V) : Fin (k+1) → V :=
  PathCleaning.segment p 1 k (by omega)
abbrev oldPair (p : Fin (k+2+1) → V) : V × V := (p 1, p ⟨k+1, by omega⟩)

def tokens (p : Fin (k+2+1) → V) : Finset ((V × V) ⊕ V) :=
  insert (.inl (oldPair k p)) ((interior (mid k p)).image Sum.inr)

@[simp] theorem pair_mem_tokens (p : Fin (k+2+1) → V) (e : V × V) :
    Sum.inl e ∈ tokens k p ↔ e = oldPair k p := by simp [tokens]
@[simp] theorem vertex_mem_tokens (p : Fin (k+2+1) → V) (v : V) :
    Sum.inr v ∈ tokens k p ↔ v ∈ interior (mid k p) := by simp [tokens]

theorem card_tokens_le (hk : 1 ≤ k) (p : Fin (k+2+1) → V) :
    (tokens k p).card ≤ k := by
  have h := card_interior_le (mid k p)
  have h' := (card_insert_le (.inl (oldPair k p)) ((interior (mid k p)).image Sum.inr)).trans
    (Nat.add_le_add_right (card_image_le) 1)
  dsimp [tokens]
  omega

/-- Fixing old endpoints leaves at most the clean `k`-fiber capacity. -/
theorem card_oldPair_le (a b : V) (P : Finset (Fin (k+2+1) → V))
    (hP : ∀ p ∈ P, IsSimplePath G p ∧ CleanUpTo G L k p ∧ p 0 = a ∧ p (Fin.last (k+2)) = b)
    (e : V × V) :
    (P.filter (fun p => oldPair k p = e)).card ≤ cleanCapacity L k := by
  apply le_trans ?_ (card_cleanFiber_le G L k e.1 e.2)
  apply card_le_card_of_injOn (mid k)
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hs, hc, _, _⟩ := hP p hp
    apply (mem_cleanFiber G).mpr
    refine ⟨(mem_endpointFiber G).mpr ⟨?_, segment_simple G hs 1 k (by omega), ?_⟩,
      CleanUpTo.segment G hc 1 k (by omega) le_rfl⟩
    · exact congrArg Prod.fst he
    · simpa [mid, oldPair, PathCleaning.segment, Nat.add_comm] using congrArg Prod.snd he
  · intro p hp q hq h
    have hp' := hP p (mem_filter.mp hp).1
    have hq' := hP q (mem_filter.mp hq).1
    funext i
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0
      rw [hi, hp'.2.2.1, hq'.2.2.1]
    by_cases he : i.val = k+2
    · have hi : i = Fin.last (k+2) := Fin.ext he
      rw [hi, hp'.2.2.2, hq'.2.2.2]
    · have hh := congrFun h ⟨i.val-1, by omega⟩
      simpa [mid, PathCleaning.segment, Nat.add_sub_of_le (by omega : 1 ≤ i.val)] using hh

/-- Interior incidence is controlled by the two clean fibers to the fixed anchors. -/
theorem card_middle_at_le (a b v : V) (P : Finset (Fin (k+2+1) → V))
    (hP : ∀ p ∈ P, IsSimplePath G p ∧ CleanUpTo G L k p ∧ p 0 = a ∧ p (Fin.last (k+2)) = b)
    (i : Fin (k-1)) :
    (P.filter (fun p => p ⟨i.val+2, by omega⟩ = v)).card ≤
      cleanCapacity L (i.val+2) * cleanCapacity L (k-i.val) := by
  let t := i.val+2
  have ht : t ≤ k ∧ 2 ≤ t ∧ k-i.val ≤ k ∧ t+(k-i.val)=k+2 := by dsimp [t]; omega
  let cut := fun p : Fin (k+2+1) → V =>
    (PathCleaning.segment p 0 t (by omega), PathCleaning.segment p t (k+2-t) (by omega))
  have hb : (P.filter (fun p => p ⟨i.val+2, by omega⟩ = v)).card ≤
      ((cleanFiber G L t a v) ×ˢ (cleanFiber G L (k+2-t) v b)).card := by
    apply card_le_card_of_injOn cut
    · intro p hp
      obtain ⟨hp, hv⟩ := mem_filter.mp hp
      obtain ⟨hs, hc, h0, he⟩ := hP p hp
      apply mem_product.mpr
      constructor
      · apply (mem_cleanFiber G).mpr
        refine ⟨(mem_endpointFiber G).mpr ⟨?_, segment_simple G hs 0 t (by omega), ?_⟩,
          CleanUpTo.segment G hc 0 t (by omega) (by omega)⟩
        · simpa [cut, PathCleaning.segment] using h0
        · simpa [cut, PathCleaning.segment, t] using hv
      · apply (mem_cleanFiber G).mpr
        refine ⟨(mem_endpointFiber G).mpr ⟨?_, segment_simple G hs t (k+2-t) (by omega), ?_⟩,
          CleanUpTo.segment G hc t (k+2-t) (by omega) (by omega)⟩
        · simpa [cut, PathCleaning.segment, t] using hv
        · simpa [cut, PathCleaning.segment, Nat.add_sub_of_le (by omega : t ≤ k+2), Fin.last] using he
    · exact (split_injective (by omega : t ≤ k+2)).injOn
  rw [card_product] at hb
  have ht' : k+2-t=k-i.val := by omega
  rw [ht'] at hb
  exact hb.trans (Nat.mul_le_mul (card_cleanFiber_le G L t a v) (card_cleanFiber_le G L (k-i.val) v b))

def selectionCapacity : ℕ := cleanCapacity L k +
  ∑ i : Fin (k-1), cleanCapacity L (i.val+2) * cleanCapacity L (k-i.val)

theorem card_token_incidence_le (a b : V) (P : Finset (Fin (k+2+1) → V))
    (hP : ∀ p ∈ P, IsSimplePath G p ∧ CleanUpTo G L k p ∧ p 0 = a ∧ p (Fin.last (k+2)) = b)
    (z : (V × V) ⊕ V) :
    (P.filter (fun p => z ∈ tokens k p)).card ≤ selectionCapacity L k := by
  cases z with
  | inl e =>
    simpa only [pair_mem_tokens, eq_comm, selectionCapacity] using
      (card_oldPair_le G L k a b P hP e).trans (Nat.le_add_right _ _)
  | inr v =>
    have hsub : P.filter (fun p => Sum.inr v ∈ tokens k p) ⊆
        univ.biUnion (fun i : Fin (k-1) => P.filter (fun p => p ⟨i.val+2, by omega⟩ = v)) := by
      intro p hp
      obtain ⟨hp, hv⟩ := mem_filter.mp hp
      obtain ⟨i, hi⟩ := (mem_interior _ _).mp ((vertex_mem_tokens k p v).mp hv)
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hp, ?_⟩⟩
      simpa [mid, PathCleaning.segment, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
    exact (card_le_card hsub).trans (card_biUnion_le.trans
      ((sum_le_sum (fun i _ => card_middle_at_le G L k a b v P hP i)).trans
        (Nat.le_add_left _ _)))

/-- A compatible subfamily, with distinct old pairs and globally disjoint
interiors. This is valid without an interior when `k=1`. -/
theorem select_paths (hk : 1 ≤ k) (a b : V) (P : Finset (Fin (k+2+1) → V))
    (hP : ∀ p ∈ P, IsSimplePath G p ∧ CleanUpTo G L k p ∧ p 0 = a ∧ p (Fin.last (k+2)) = b) :
    ∃ S ⊆ P, (S : Set (Fin (k+2+1) → V)).PairwiseDisjoint (tokens k) ∧
      P.card ≤ S.card * k * selectionCapacity L k := by
  obtain ⟨S, hS, hd, _, hb⟩ := exists_disjoint_subfamily_card P (tokens k) k (selectionCapacity L k)
    (fun p _ => ⟨.inl (oldPair k p), mem_insert_self _ _⟩)
    (fun p _ => card_tokens_le k hk p) (card_token_incidence_le G L k a b P hP)
  exact ⟨S,hS,hd,hb⟩

end Selector
end AnchoredUpper
