import Submission.ExtremalBasics

/-!
# The exact perfect-matching boundary

For positive `r` and `k`, an `r`-uniform hypergraph on exactly `r*k` vertices
with no `k`-matching has at most `(r*k - 1).choose r` edges.

We average over all bijections `Fin k × Fin r ≃ Fin (r*k)`. The images of
`{i} × Fin r` are `k` disjoint `r`-sets, at most `k-1` of which can be edges. Permuting
the vertices shows that every `r`-set occurs in the same positive number of
these labelled perfect partitions. Two finite double counts, followed by
cancellation, give `k * |H| ≤ (k-1) * (r*k).choose r`.

The clique lower construction in `Submission.ExtremalBasics` then gives the
exact supremum, and its `max_lower_bound` identifies the displayed maximum
with the clique term. This is only the boundary `n = r*k`, not the full
Erdős matching conjecture. This file does not import `Submission.Spec`.
-/

namespace Erdos1020

/-- Double counting in a regular incidence system. -/
lemma regular_incidence_bound {α β : Type*} [Fintype β]
    (U A : Finset α) (R : α → β → Prop) [∀ a p, Decidable (R a p)] (d q b : ℕ)
    (hd : 0 < d) (hAU : A ⊆ U)
    (hrow : ∀ a ∈ U, (Finset.univ.bipartiteAbove R a).card = d)
    (hcol : ∀ p, (U.bipartiteBelow R p).card = q)
    (hbound : ∀ p, (A.bipartiteBelow R p).card ≤ b) :
    q * A.card ≤ b * U.card := by
  classical
  have htotal : U.card * d = Fintype.card β * q := by
    simpa using Finset.card_mul_eq_card_mul R hrow (fun p _ ↦ hcol p)
  have hsub : A.card * d ≤ Fintype.card β * b := by
    simpa using Finset.card_mul_le_card_mul R
      (fun a ha ↦ (hrow a (hAU ha)).ge) (fun p _ ↦ hbound p)
  apply Nat.le_of_mul_le_mul_right (c := d) _ hd
  calc
    (q * A.card) * d = q * (A.card * d) := by ac_rfl
    _ ≤ q * (Fintype.card β * b) := Nat.mul_le_mul_left _ hsub
    _ = b * (U.card * d) := by rw [htotal]; ac_rfl
    _ = (b * U.card) * d := by ac_rfl

namespace PerfectBoundary

/-- A bijection labels the vertices of a perfect partition, including labels within blocks. -/
abbrev Labeling (r k : ℕ) := (Fin k × Fin r) ≃ Fin (r * k)

def block {r k : ℕ} (p : Labeling r k) (i : Fin k) : Set (Fin (r * k)) :=
  Set.range (fun j : Fin r ↦ p (i, j))

noncomputable def blocks {r k : ℕ} (p : Labeling r k) : Finset (Set (Fin (r * k))) :=
  Finset.univ.image (block p)

lemma block_ncard {r k : ℕ} (p : Labeling r k) (i : Fin k) :
    (block p i).ncard = r := by
  rw [block, Set.ncard_range_of_injective]
  · exact Nat.card_fin r
  · intro a b h
    exact congrArg Prod.snd (p.injective h)

lemma block_injective {r k : ℕ} (hr : 0 < r) (p : Labeling r k) :
    Function.Injective (block p) := by
  intro i j hij
  have hmem : p (i, ⟨0, hr⟩) ∈ block p j := hij ▸ ⟨⟨0, hr⟩, rfl⟩
  obtain ⟨a, ha⟩ := hmem
  exact (congrArg Prod.fst (p.injective ha)).symm

lemma block_disjoint {r k : ℕ} (p : Labeling r k) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (block p i) (block p j) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, h⟩
  exact hij (congrArg Prod.fst (p.injective h)).symm

lemma blocks_card {r k : ℕ} (hr : 0 < r) (p : Labeling r k) :
    (blocks p).card = k := by
  rw [blocks, Finset.card_image_of_injective _ (block_injective hr p)]
  simp

lemma blocks_uniform {r k : ℕ} (p : Labeling r k) {e : Set (Fin (r * k))}
    (he : e ∈ blocks p) : e.ncard = r := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact block_ncard p i

lemma blocks_disjoint {r k : ℕ} (p : Labeling r k) :
    (↑(blocks p) : Set (Set (Fin (r * k)))).PairwiseDisjoint id := by
  intro e he f hf hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
  exact block_disjoint p (fun h ↦ hne (congrArg (block p) h))

lemma block_trans {r k : ℕ} (p : Labeling r k) (σ : Equiv.Perm (Fin (r * k)))
    (i : Fin k) : block (p.trans σ) i = σ '' block p i := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨p (i, j), ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩

lemma blocks_trans {r k : ℕ} (p : Labeling r k) (σ : Equiv.Perm (Fin (r * k))) :
    blocks (p.trans σ) = (blocks p).image (Set.image σ) := by
  simp only [blocks, Finset.image_image]
  congr 1
  funext i
  exact block_trans p σ i

lemma exists_perm_image_eq {α : Type*} [Fintype α] (s t : Set α)
    (h : s.ncard = t.ncard) : ∃ σ : Equiv.Perm α, σ '' s = t := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq
    (Set.toFinite s).toFinset (Set.toFinite t).toFinset
    (by simpa only [← Set.ncard_eq_toFinset_card] using h)
  refine ⟨σ, ?_⟩
  have hc := congrArg (fun a : Finset α ↦ (a : Set α)) hσ
  simpa only [Finset.coe_map, Equiv.coe_toEmbedding, Set.Finite.coe_toFinset] using hc

lemma incidence_regular {r k : ℕ} (s t : Set (Fin (r * k))) (h : s.ncard = t.ncard) :
    (Finset.univ.filter (fun p : Labeling r k ↦ s ∈ blocks p)).card =
      (Finset.univ.filter (fun p : Labeling r k ↦ t ∈ blocks p)).card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq s t h
  apply Finset.card_equiv (Equiv.equivCongr (Equiv.refl _) σ)
  intro p
  change (p ∈ Finset.univ.filter (fun p ↦ s ∈ blocks p)) ↔
    (p.trans σ ∈ Finset.univ.filter (fun p ↦ t ∈ blocks p))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [blocks_trans]
  constructor
  · intro hs
    exact Finset.mem_image.mpr ⟨s, hs, hσ⟩
  · intro ht
    obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp ht
    have has : a = s := σ.injective.image_injective (hat.trans hσ.symm)
    simpa only [has] using ha

lemma blocks_edge_count_le {r k : ℕ} (hr : 0 < r) (p : Labeling r k)
    (H : Hypergraph (Fin (r * k)))
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ((Set.toFinite H.edgeSet).toFinset.filter (fun e ↦ e ∈ blocks p)).card ≤ k - 1 := by
  classical
  let B := (Set.toFinite H.edgeSet).toFinset.filter (fun e ↦ e ∈ blocks p)
  have hsub : B ⊆ blocks p := fun e he ↦ (Finset.mem_filter.mp he).2
  have hle : B.card ≤ k := (Finset.card_le_card hsub).trans_eq (blocks_card hr p)
  change B.card ≤ k - 1
  by_contra hn
  have heq : B = blocks p := Finset.eq_of_subset_of_card_le hsub (by
    rw [blocks_card hr p]
    omega)
  apply hm
  refine ⟨(↑(blocks p) : Set (Set (Fin (r * k)))), ?_, ?_, blocks_disjoint p⟩
  · intro e he
    have heB : e ∈ B := heq.symm ▸ he
    exact (Set.toFinite H.edgeSet).mem_toFinset.mp (Finset.mem_filter.mp heB).1
  · rw [Set.ncard_coe_finset, blocks_card hr p]

end PerfectBoundary

/-- Perfect-partition averaging at `n = r*k`. Each labeling has at most `k-1`
    edges of `H`, and every `r`-set is incident to the same number of labelings. -/
theorem edge_count_mul_le_of_no_perfect_matching (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (H : Hypergraph (Fin (r * k))) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    k * H.edgeSet.ncard ≤ (k - 1) * (r * k).choose r := by
  classical
  let U := (Set.toFinite {e : Set (Fin (r * k)) | e.ncard = r}).toFinset
  let A := (Set.toFinite H.edgeSet).toFinset
  let R : Set (Fin (r * k)) → PerfectBoundary.Labeling r k → Prop :=
    fun e p ↦ e ∈ PerfectBoundary.blocks p
  let p₀ : PerfectBoundary.Labeling r k := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let e₀ := PerfectBoundary.block p₀ ⟨0, hk⟩
  let d := (Finset.univ.bipartiteAbove R e₀).card
  have hd : 0 < d := by
    apply Finset.card_pos.mpr
    refine ⟨p₀, ?_⟩
    simp [Finset.bipartiteAbove, R, e₀, PerfectBoundary.blocks]
  have hAU : A ⊆ U := by
    intro e he
    exact (Set.toFinite _).mem_toFinset.mpr
      (hu e ((Set.toFinite H.edgeSet).mem_toFinset.mp he))
  have hrow : ∀ e ∈ U, (Finset.univ.bipartiteAbove R e).card = d := by
    intro e he
    have hec : e.ncard = r :=
      (Set.toFinite {e : Set (Fin (r * k)) | e.ncard = r}).mem_toFinset.mp he
    exact PerfectBoundary.incidence_regular e e₀
      (hec.trans (PerfectBoundary.block_ncard p₀ ⟨0, hk⟩).symm)
  have hcol : ∀ p, (U.bipartiteBelow R p).card = k := by
    intro p
    have heq : U.bipartiteBelow R p = PerfectBoundary.blocks p := by
      ext e
      simp only [Finset.mem_bipartiteBelow]
      constructor
      · exact fun he ↦ he.2
      · intro he
        exact ⟨(Set.toFinite _).mem_toFinset.mpr (PerfectBoundary.blocks_uniform p he), he⟩
    rw [heq, PerfectBoundary.blocks_card hr p]
  have hbound : ∀ p, (A.bipartiteBelow R p).card ≤ k - 1 := by
    intro p
    exact PerfectBoundary.blocks_edge_count_le hr p H hm
  have h := regular_incidence_bound U A R d k (k - 1) hd hAU hrow hcol hbound
  have hA : A.card = H.edgeSet.ncard := (Set.ncard_eq_toFinset_card _).symm
  have hU : U.card = (r * k).choose r := by
    rw [← uniform_count]
    exact (Set.ncard_eq_toFinset_card _).symm
  simpa only [hA, hU] using h

/-- The binomial identity that turns perfect-partition averaging into the clique bound. -/
lemma boundary_choose_identity (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    k * (r * k - 1).choose r = (k - 1) * (r * k).choose r := by
  have hp : r * k - 1 + 1 = r * k := Nat.sub_add_cancel (Nat.mul_pos hr hk)
  apply Nat.eq_of_mul_eq_mul_left hr
  calc
    r * (k * (r * k - 1).choose r) = (r * k - 1).choose r * (r * k) := by ac_rfl
    _ = (r * k).choose r * (r * k - r) := by
      simpa only [hp] using Nat.choose_mul_succ_eq (r * k - 1) r
    _ = r * ((k - 1) * (r * k).choose r) := by
      rw [show r * k - r = r * (k - 1) by simp [Nat.mul_sub_left_distrib]]
      ac_rfl

/-- At exactly `r*k` vertices, forbidding a perfect matching gives the sharp clique bound. -/
theorem edge_count_le_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (H : Hypergraph (Fin (r * k))) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ (r * k - 1).choose r := by
  apply Nat.le_of_mul_le_mul_left (c := k) _ hk
  rw [boundary_choose_identity r k hr hk]
  exact edge_count_mul_le_of_no_perfect_matching r k hr hk H hu hm

/-- The clique on `r*k-1` vertices is optimal at `n = r*k`. -/
theorem sSup_admissibleEdgeCounts_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    sSup (admissibleEdgeCounts (r * k) r k) = (r * k - 1).choose r := by
  apply le_antisymm
  · apply csSup_le'
    rintro m ⟨H, _, hu, hm, rfl⟩
    exact edge_count_le_at_mul r k hr hk H hu hm
  · exact le_csSup (admissibleEdgeCounts_bddAbove (r * k) r k)
      (clique_lower_construction (r * k) r k hr hk (Nat.sub_le _ _))

/-- At the perfect-matching boundary, the clique term dominates the cover term.
    This follows from the two lower constructions and the averaging upper bound. -/
theorem max_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) = (r * k - 1).choose r := by
  refine le_antisymm ?_ (le_max_left _ _)
  calc
    _ ≤ sSup (admissibleEdgeCounts (r * k) r k) :=
      max_lower_bound (r * k) r k hr hk (Nat.sub_le _ _)
    _ = _ := sSup_admissibleEdgeCounts_at_mul r k hr hk

/-- The displayed extremal formula, restricted to exactly `n = r*k`. -/
theorem formula_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    sSup (admissibleEdgeCounts (r * k) r k) =
      max ((r * k - 1).choose r)
        ((r * k).choose r - (r * k - k + 1).choose r) := by
  rw [sSup_admissibleEdgeCounts_at_mul r k hr hk, max_at_mul r k hr hk]

end Erdos1020
