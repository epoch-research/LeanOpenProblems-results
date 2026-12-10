import Submission.ShortWitness

/-!
# Finite search trees for edge deletion

If non-two-colorability after *partially* deleting edges can be witnessed on at most
`m` vertices, then failure of *every* set of at most `k` deletions can be witnessed on
a single set of at most `branchBound k m` vertices. At each node, branch by all possible
edges of its witness, taking a new edge as the next deletion. A successful set of deletions
would have to follow one of these branches at every step.
-/

namespace Erdos74Tools

open SimpleGraph

variable {V : Type*}

/-- Bound for the total number of vertices at nodes of a depth `n` search tree. -/
def branchBound : ℕ → ℕ → ℕ
  | 0, m => m
  | n + 1, m => m + (m*m) * branchBound n m

private theorem branchAux (G : SimpleGraph V) (X : Finset V) (k m : ℕ)
    (hwitness : ∀ D : Finset (Sym2 V), D.card ≤ k → ∃ T : Finset V, T ⊆ X ∧
      T.card ≤ m ∧ ¬ ∃ b, Good G T D b) (n : ℕ) (D : Finset (Sym2 V))
    (hk : D.card + n ≤ k) : ∃ U : Finset V, U ⊆ X ∧ U.card ≤ branchBound n m ∧
      ∀ D' : Finset (Sym2 V), D ⊆ D' → D'.card ≤ D.card + n → ¬ ∃ b, Good G U D' b := by
  classical
  induction n generalizing D with
  | zero =>
    obtain ⟨T, hTX, hTcard, hTbad⟩ := hwitness D (by omega)
    refine ⟨T, hTX, hTcard, ?_⟩
    intro D' hDD' hD'card
    rwa [← Finset.eq_of_subset_of_card_le hDD' (by omega)]
  | succ n ih =>
    obtain ⟨T, hTX, hTcard, hTbad⟩ := hwitness D (by omega)
    let K := (T ×ˢ T).filter fun p : V×V => s(p.1,p.2) ∉ D
    let edge (p : K) := s(p.val.1,p.val.2)
    have hcard (p : K) : (insert (edge p) D).card = D.card + 1 :=
      Finset.card_insert_of_notMem (Finset.mem_filter.mp p.property).2
    have child (p : K) := ih (insert (edge p) D) (by rw [hcard]; omega)
    choose U hUX hUcard hUbad using child
    let P := T ∪ K.attach.biUnion U
    have hTP : T ⊆ P := Finset.subset_union_left
    have hUP (p : K) : U p ⊆ P :=
      (Finset.subset_biUnion_of_mem U (K.mem_attach p)).trans Finset.subset_union_right
    refine ⟨P, Finset.union_subset hTX (Finset.biUnion_subset.mpr fun p _ => hUX p), ?_, ?_⟩
    · have hK : K.card ≤ m*m := calc
        K.card ≤ (T ×ˢ T).card := Finset.card_filter_le ..
        _ = T.card * T.card := Finset.card_product ..
        _ ≤ m*m := Nat.mul_le_mul hTcard hTcard
      calc
        P.card ≤ T.card + (K.attach.biUnion U).card := Finset.card_union_le ..
        _ ≤ m + K.attach.card * branchBound n m := Nat.add_le_add hTcard
          (Finset.card_biUnion_le_card_mul _ _ _ fun p _ => hUcard p)
        _ ≤ branchBound (n + 1) m := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Finset.card_attach.symm ▸ hK)) _
    · intro D' hDD' hD'card ⟨b, hb⟩
      have hfail : ¬ Good G T D b := fun h => hTbad ⟨b,h⟩
      simp only [Good, not_forall, exists_prop, not_not] at hfail
      obtain ⟨x, hx, y, hy, hxy, he, hbxy⟩ := hfail
      have hex : s(x,y) ∈ D' := by
        by_contra hnot
        exact hb x (hTP hx) y (hTP hy) hxy hnot hbxy
      let p : K := ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,he⟩⟩
      apply hUbad p D' (Finset.insert_subset_iff.mpr ⟨hex,hDD'⟩) (by rw [hcard]; omega)
      exact ⟨b, fun v hv w hw hadj hnot => hb v (hUP p hv) w (hUP p hw) hadj hnot⟩

/-- A bounded set on which no choice of at most `k` deletions works. -/
theorem branchWitness (G : SimpleGraph V) (X : Finset V) (k m : ℕ)
    (h : ∀ D : Finset (Sym2 V), D.card ≤ k → ∃ T : Finset V, T ⊆ X ∧
      T.card ≤ m ∧ ¬ ∃ b, Good G T D b) : ∃ U : Finset V, U ⊆ X ∧
      U.card ≤ branchBound k m ∧ ¬ ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∃ b, Good G U D b := by
  obtain ⟨U,hUX,hcard,hbad⟩ := branchAux G X k m h k ∅ (by simp)
  refine ⟨U,hUX,hcard,?_⟩
  rintro ⟨D,hd,hb⟩
  exact hbad D (Finset.empty_subset _) (by simpa) hb


/-- Local bounded-cost bipartization propagates to the whole of a bounded-radius cover. -/
theorem ballBipartize (G : SimpleGraph V) (X C : Finset V) (r k : ℕ)
    (hd : ∀ x ∈ X, ∃ a ∈ C, ∃ p : G.Walk x a, p.length ≤ r ∧ ∀ z ∈ p.support, z ∈ X)
    (hloc : ∀ U : Finset V, U ⊆ X → U.card ≤ branchBound k ((2*r+2)*2^(C.card+2*k)) →
      ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∃ b, Good G U D b) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∃ b, Good G X D b := by
  classical
  by_contra hbad
  obtain ⟨U, hUX, hcard, hU⟩ := branchWitness G X k ((2*r+2)*2^(C.card+2*k)) (by
    intro D hD
    obtain ⟨T, hTX, hcard, hT⟩ := shortWitness G X C r D hd (fun h => hbad ⟨D,hD,h⟩)
    exact ⟨T, hTX, hcard.trans <| Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)), hT⟩)
  exact hU (hloc U hUX hcard)

end Erdos74Tools
