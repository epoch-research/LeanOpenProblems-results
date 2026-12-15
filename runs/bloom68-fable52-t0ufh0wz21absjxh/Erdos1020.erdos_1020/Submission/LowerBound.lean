import Submission.Spec

/-!
# Erdős 1020: the (easy) lower bound

This file proves the inequality `max (...) ≤ f n r k`, i.e. the two classical constructions
(a clique on `r*k-1` vertices, and all edges meeting a fixed `(k-1)`-set).
The reverse inequality is the Erdős Matching Conjecture, which is NOT proved here.
-/

namespace Erdos1020

open Finset

lemma f_bddAbove (n r k : ℕ) : BddAbove {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧ (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧ H.edgeSet.ncard = m} := by
  refine ⟨Nat.card (Set (Fin n)), ?_⟩
  rintro m ⟨H, -, -, -, rfl⟩
  exact Set.ncard_le_card _

lemma le_f {n r k : ℕ} (E : Set (Set (Fin n))) (hE : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) : E.ncard ≤ f n r k := by
  unfold f
  apply le_csSup (f_bddAbove n r k)
  exact ⟨⟨Set.univ, E, fun _ _ => Set.subset_univ _⟩, rfl, hE, hM, rfl⟩

lemma card_le_f {n r k : ℕ} (𝒜 : Finset (Finset (Fin n))) (hr : ∀ s ∈ 𝒜, s.card = r)
    (hM : ∀ ℳ ⊆ 𝒜, ℳ.card = k → ¬ (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝒜.card ≤ f n r k := by
  have hinj : Function.Injective (fun s : Finset (Fin n) => (s : Set (Fin n))) :=
    Finset.coe_injective
  have hcard : ((fun s : Finset (Fin n) => (s : Set (Fin n))) ''
      (𝒜 : Set (Finset (Fin n)))).ncard = 𝒜.card := by
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rw [← hcard]
  apply le_f
  · rintro e ⟨s, hs, rfl⟩
    rw [Set.ncard_coe_finset]
    exact hr s hs
  · rintro ⟨M, hMsub, hMk, hMdisj⟩
    obtain ⟨t, ht, rfl⟩ := Set.subset_image_iff.mp hMsub
    have htfin : t.Finite := 𝒜.finite_toSet.subset ht
    refine hM htfin.toFinset ?_ ?_ ?_
    · intro s hs
      exact ht (htfin.mem_toFinset.mp hs)
    · rw [← hMk, Set.ncard_image_of_injective _ hinj, Set.ncard_eq_toFinset_card t htfin]
    · intro a ha b hb hab
      have ha' : a ∈ t := by simpa using ha
      have hb' : b ∈ t := by simpa using hb
      have h := hMdisj (Set.mem_image_of_mem _ ha') (Set.mem_image_of_mem _ hb')
        (fun h => hab (hinj h))
      simp only [Function.onFun, id] at h ⊢
      exact Finset.disjoint_coe.mp h

theorem clique_le_f (r n k : ℕ) (hr : 0 < r) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ f n r k := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := r * k - 1) (by simpa using hrk)
  have h := card_le_f (n := n) (r := r) (k := k) (T.powersetCard r) ?_ ?_
  · rwa [Finset.card_powersetCard, hT] at h
  · intro s hs
    exact (Finset.mem_powersetCard.mp hs).2
  · intro ℳ hℳ hcard hdisj
    have hsub : ℳ.biUnion id ⊆ T := by
      intro x hx
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_powersetCard.mp (hℳ hs)).1 hxs
    have hsum : (ℳ.biUnion id).card = k * r := by
      rw [Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)]
      have hall : ∀ s ∈ ℳ, (id s).card = r :=
        fun s hs => (Finset.mem_powersetCard.mp (hℳ hs)).2
      rw [Finset.sum_congr rfl hall]
      simp [hcard]
    have hle := Finset.card_le_card hsub
    rw [hsum, hT] at hle
    have hpos : 0 < r * k := Nat.mul_pos hr hk
    have : k * r = r * k := Nat.mul_comm k r
    omega

theorem star_le_f (r n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  obtain ⟨S₀, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k - 1) (by simp; omega)
  have h := card_le_f (n := n) (r := r) (k := k)
    (((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun s => ¬ Disjoint s S₀)) ?_ ?_
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)).powersetCard r) (p := fun s => ¬ Disjoint s S₀)
    have hneg : (((Finset.univ : Finset (Fin n)).powersetCard r).filter
        (fun s => ¬ ¬ Disjoint s S₀)) = (S₀ᶜ).powersetCard r := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        not_not]
      constructor
      · rintro ⟨hc, hd⟩
        refine ⟨?_, hc⟩
        intro x hx
        rw [Finset.mem_compl]
        exact fun hx' => Finset.disjoint_left.mp hd hx hx'
      · rintro ⟨hsub, hc⟩
        refine ⟨hc, ?_⟩
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact Finset.mem_compl.mp (hsub hx) hx'
    rw [hneg, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl, hS] at hsplit
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    have hnk : n - (k - 1) = n - k + 1 := by omega
    rw [hnk] at hsplit
    omega
  · intro s hs
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  · intro ℳ hℳ hcard hdisj
    have hsub : ℳ.biUnion (fun s => s ∩ S₀) ⊆ S₀ := by
      intro x hx
      obtain ⟨s, -, hxs⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxs).2
    have hsum : (ℳ.biUnion (fun s => s ∩ S₀)).card = ∑ s ∈ ℳ, (s ∩ S₀).card := by
      apply Finset.card_biUnion
      intro a ha b hb hab
      have := hdisj ha hb hab
      simp only [Function.onFun, id] at this
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left this)
    have hge : ℳ.card ≤ ∑ s ∈ ℳ, (s ∩ S₀).card := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro s hs
      have hnd : ¬ Disjoint s S₀ := (Finset.mem_filter.mp (hℳ hs)).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨a, ha, ha'⟩ := hnd
      exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, ha'⟩⟩
    have hle := Finset.card_le_card hsub
    rw [hsum, hS] at hle
    omega

/-- The lower bound in Erdős problem 1020 (the two extremal constructions). -/
theorem lower_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  apply max_le
  · exact clique_le_f r n k (by omega) hk hrk
  · apply star_le_f r n k hk
    have h3 : 3 * k ≤ r * k := Nat.mul_le_mul_right k hr
    omega

end Erdos1020
