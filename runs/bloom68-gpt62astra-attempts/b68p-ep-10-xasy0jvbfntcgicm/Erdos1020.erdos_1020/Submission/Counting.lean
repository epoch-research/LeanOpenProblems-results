import FormalConjecturesUtil

/-! # The random-packing bound for uniform set families

Double count incidences with all embeddings of a rectangular array into the vertex set.
The images of the rows form a packing, and every set of the prescribed size has the
same incidence count by relabeling the vertices.
-/

namespace Erdos1020
namespace Counting

theorem incidence_bound {α β : Type*} {U E : Finset α} (hEU : E ⊆ U)
    (P : Finset β) (hP : P.Nonempty) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    {q s : ℕ} (hconst : ∀ a ∈ U, ∀ b ∈ U,
      (P.bipartiteAbove R a).card = (P.bipartiteAbove R b).card)
    (htot : ∀ x ∈ P, (U.bipartiteBelow R x).card = q)
    (hcap : ∀ x ∈ P, (E.bipartiteBelow R x).card ≤ s) : E.card * q ≤ U.card * s := by
  classical
  obtain hU | hU := U.eq_empty_or_nonempty
  · have hE : E = ∅ := Finset.subset_empty.mp (hU ▸ hEU)
    simp [hE, hU]
  obtain ⟨a, ha⟩ := hU
  let d := (P.bipartiteAbove R a).card
  have hu : U.card * d = P.card * q :=
    Finset.card_mul_eq_card_mul R (fun b hb => hconst b hb a ha) htot
  have he : E.card * d ≤ P.card * s :=
    Finset.card_mul_le_card_mul R (fun b hb => (hconst a ha b (hEU hb)).le) hcap
  apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr hP)
  calc
    P.card * (E.card * q) = E.card * (P.card * q) := by ring
    _ = U.card * (E.card * d) := by rw [← hu]; ring
    _ ≤ U.card * (P.card * s) := Nat.mul_le_mul_left _ he
    _ = P.card * (U.card * s) := by ring

private abbrev Packing (n r q : ℕ) := (Fin q × Fin r) ↪ Fin n

private def row {n r q : ℕ} (p : Packing n r q) (i : Fin q) : Set (Fin n) :=
  Set.range fun j : Fin r => p (i,j)

private lemma row_size {n r q : ℕ} (p : Packing n r q) (i : Fin q) : (row p i).ncard = r := by
  rw [row, Set.ncard_range_of_injective]
  · simp
  · intro j j' h
    exact congrArg Prod.snd (p.injective h)

private lemma rows_disjoint {n r q : ℕ} (p : Packing n r q) :
    Pairwise (fun i j => Disjoint (row p i) (row p j)) := by
  rintro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨v, rfl⟩ ⟨w, hw⟩
  exact hij (congrArg Prod.fst (p.injective hw)).symm

private lemma rows_injective {n r q : ℕ} (hr : 0 < r) (p : Packing n r q) :
    Function.Injective (row p) := by
  intro i j h
  by_contra hij
  let z : Fin r := ⟨0, hr⟩
  have hi : p (i,z) ∈ row p i := ⟨z, rfl⟩
  exact Set.disjoint_left.mp (rows_disjoint p hij) hi (h ▸ hi)

private def incid {n r q : ℕ} (e : Set (Fin n)) (p : Packing n r q) : Prop :=
  e ∈ Set.range (row p)

open Set in
private lemma incid_const {n r q : ℕ} {a b : Set (Fin n)} (hab : a.ncard = b.ncard) :
    by classical exact
      (Finset.univ.bipartiteAbove (incid (q := q) (r := r)) a).card =
        (Finset.univ.bipartiteAbove (incid (q := q) (r := r)) b).card := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq a.toFinset b.toFinset (by rwa [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'])
  have hσ' : σ '' a = b := by
    simpa using congrArg (fun t : Finset (Fin n) => (t : Set (Fin n))) hσ
  let γ := (Equiv.refl (Fin q × Fin r)).embeddingCongr σ
  apply Finset.card_equiv γ
  intro p
  simp only [Finset.mem_bipartiteAbove, Finset.mem_univ, true_and, incid, Set.mem_range]
  have hrow (i : Fin q) : row (γ p) i = σ '' (row p i) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨_, ⟨z,rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z,rfl⟩,rfl⟩; exact ⟨z,rfl⟩
  simp_rw [hrow, ← hσ', Set.image_injective.mpr σ.injective |>.eq_iff]

/-- A packing of `q` disjoint rows of size `r` gives the random-packing bound
`|E| q ≤ choose(n,r) (k−1)` whenever `E` has no `k` pairwise disjoint edges. -/
theorem packing_bound {n r k q : ℕ} (hr : 0 < r) (hn : r*q ≤ n)
    (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard * q ≤ n.choose r * (k-1) := by
  classical
  let U : Set (Set (Fin n)) := {e | e ⊆ Set.univ ∧ e.ncard = r}
  have hU : U.ncard = n.choose r := by
    simpa only [Set.ncard_univ, Nat.card_fin] using
      Set.ncard_powerset_ncard (Set.univ : Set (Fin n)).toFinite r
  have hEU : E.toFinset ⊆ U.toFinset := by
    intro e he
    exact Set.mem_toFinset.mpr ⟨Set.subset_univ _, hu _ (Set.mem_toFinset.mp he)⟩
  let R := incid (n := n) (q := q) (r := r)
  have hP : Nonempty (Packing n r q) := Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hn)
  rw [← hU, E.ncard_eq_toFinset_card', U.ncard_eq_toFinset_card']
  apply incidence_bound hEU (Finset.univ : Finset (Packing n r q)) Finset.univ_nonempty R
  · intro a ha b hb
    exact incid_const ((Set.mem_toFinset.mp ha).2.trans (Set.mem_toFinset.mp hb).2.symm)
  · intro p _
    have heq : U.toFinset.bipartiteBelow R p = (Set.range (row p)).toFinset := by
      ext a
      simp only [Finset.mem_bipartiteBelow, Set.mem_toFinset]
      exact ⟨And.right, fun h => ⟨by obtain ⟨i,rfl⟩ := h; exact ⟨Set.subset_univ _, row_size _ _⟩,h⟩⟩
    rw [heq, ← Set.ncard_eq_toFinset_card', Set.ncard_range_of_injective (rows_injective hr p)]
    simp
  · intro p _
    let A := E.toFinset.bipartiteBelow R p
    change A.card ≤ k-1
    by_contra! h
    have : k ≤ (A : Set (Set (Fin n))).ncard := by simp; omega
    obtain ⟨M, hM, hcard⟩ := Set.exists_subset_card_eq this
    apply hm ⟨M, ?_, hcard, ?_⟩
    · intro e he
      exact Set.mem_toFinset.mp ((Finset.mem_bipartiteBelow R).mp (hM he)).1
    · intro a ha b hb hne
      obtain ⟨i,hi⟩ := ((Finset.mem_bipartiteBelow R).mp (hM ha)).2
      obtain ⟨j,hj⟩ := ((Finset.mem_bipartiteBelow R).mp (hM hb)).2
      subst a b
      exact rows_disjoint p (fun h => hne (congrArg _ h))

end Counting
end Erdos1020
