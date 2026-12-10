import Submission.EG.GlobalDefs
import Submission.EG.Rotation
import Submission.EG.Dense
import Submission.EG.Scale

/-! # Uniform progress by a payable cycle or a local retirement -/

open SimpleGraph Filter
open scoped Classical

universe u

namespace Research184

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {K : ℕ}

/-- A single vertex can be retired for the price of its incident edges. -/
private theorem progress_of_degree (v : V) (hd : G.degree v ≤ K) : Progress G K := by
  let J := fromEdgeSet (G.incidenceSet v)
  have he : J.edgeSet = G.incidenceSet v := G.edgeSet_fromEdgeSet_incidenceSet v
  have hf [Fintype J.edgeSet] : J.edgeFinset = G.incidenceFinset v :=
    Finset.coe_injective (by rw [coe_edgeFinset, he, coe_incidenceFinset])
  refine Or.inr ⟨{v}, J, Finset.singleton_nonempty _, ⟨?_, ?_⟩, good_mono (good_edges J) ?_⟩
  · exact edgeSet_subset_edgeSet.mp (he ▸ G.incidenceSet_subset v)
  · intro x y hx hxy
    obtain rfl := Finset.mem_singleton.mp hx
    rw [← mem_edgeSet, he]
    exact G.mk'_mem_incidenceSet_left_iff.mpr hxy
  · simpa only [hf, card_incidenceFinset_eq_degree, Finset.card_singleton, Nat.mul_one] using hd

/-- A retirement on `A` remains valid in the ambient graph if the retired vertices
have no neighbors outside `A`. Mapping the pieces does not increase their cost. -/
private theorem progress_of_induce {A : Finset V} {B : Finset A} {J : SimpleGraph A}
    (hB : B.Nonempty) (hn : ∀ x ∈ B, G.neighborSet x ⊆ (A : Set V))
    (hr : Retires (G.induce (A : Set V)) J B) (hg : Good J (K * B.card)) : Progress G K := by
  let f : A ↪ V := Function.Embedding.subtype _
  refine Or.inr ⟨B.map f, J.map f, hB.map, ⟨?_, ?_⟩, ?_⟩
  · exact (map_monotone f hr.1).trans (G.spanningCoe_induce_le _)
  · intro v w hv he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    let y : A := ⟨w, hn x hx he⟩
    exact (map_adj_apply (f := f) (a := x) (b := y)).mpr (hr.2 hx he)
  · simpa only [Finset.card_map] using good_map f hg

omit [Fintype V] in
private theorem card_restrict {S A : Finset V} (h : S ⊆ A) :
    (S.subtype (· ∈ A)).card = S.card := by
  have hm := Finset.subtype_map_of_mem (p := (· ∈ A)) (s := S) fun _ hx => h hx
  simpa only [Finset.card_map] using congrArg Finset.card hm

/-- Pay for every edge on the local vertex set, retiring all of `S`. -/
private theorem progress_of_small {S A : Finset V} (hs : S.Nonempty) (hSA : S ⊆ A)
    (hn : ∀ x ∈ S, G.neighborSet x ⊆ (A : Set V))
    (hsize : A.card ^ 2 ≤ K * S.card) : Progress G K := by
  let H := G.induce (A : Set V)
  let B : Finset A := S.subtype (· ∈ A)
  have hc : B.card = S.card := card_restrict hSA
  apply progress_of_induce (B := B) (J := H)
  · exact Finset.card_pos.mp (hc ▸ hs.card_pos)
  · exact fun x hx => hn x (Finset.mem_subtype.mp hx)
  · exact ⟨le_rfl, fun _ he => he⟩
  · apply good_mono (good_edges H)
    calc
      H.edgeFinset.card ≤ (Fintype.card A).choose 2 := card_edgeFinset_le_card_choose_two
      _ ≤ (Fintype.card A) ^ 2 := Nat.choose_le_pow _ _
      _ ≤ K * B.card := by simpa only [hc, Fintype.card_coe] using hsize

/-- Uniformly over all finite nonempty graphs, either a cycle pays for itself or a
nonempty set of vertices can be retired at bounded cost per retired vertex. -/
theorem progress_uniform : ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V), Progress G K := by
  obtain ⟨t₀, hdense⟩ := eventually_atTop.mp dense_retire.{u}
  obtain ⟨N₀, hscale⟩ := scale_exists t₀
  let K := max 5000 (3 * N₀)
  refine ⟨K, ?_⟩
  intro V _ _ G
  by_cases hpay : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ mass p
  · exact Or.inl hpay
  by_cases hlow : ∃ x, G.degree x ≤ 1
  · obtain ⟨x, hx⟩ := hlow
    exact progress_of_degree x ((show G.degree x ≤ 5000 by omega).trans (le_max_left ..))
  have hd (x : V) : 1 < G.degree x := lt_of_not_ge fun h => hlow ⟨x, h⟩
  obtain ⟨S, v, p, hs, hp, hsub, hsize⟩ := rotation_set G hd
  let A := S ∪ S.biUnion (G.neighborFinset ·)
  have hSA : S ⊆ A := Finset.subset_union_left
  have hn (x : V) (hx : x ∈ S) : G.neighborSet x ⊆ (A : Set V) := by
    intro y hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset _ _).mpr hy⟩)
  by_cases hsmall : A.card ≤ N₀
  · apply progress_of_small hs hSA hn
    calc
      A.card ^ 2 = A.card * A.card := sq _
      _ ≤ N₀ * (3 * S.card) := Nat.mul_le_mul hsmall hsize
      _ = (3 * N₀) * S.card := by ac_rfl
      _ ≤ K * S.card := Nat.mul_le_mul_right _ (le_max_right ..)
  obtain ⟨t, ht, hmin, hmax⟩ := hscale A.card (le_of_not_ge hsmall)
  have hweight : (∑ x ∈ S, weight (G.degree x)) < 1 := calc
    _ ≤ mass p := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
      Real.rpow_nonneg (Nat.cast_nonneg (G.degree x)) _
    _ < 1 := lt_of_not_ge fun h => hpay ⟨v, p, hp, h⟩
  let U := S.filter fun x => t ^ 980 ≤ G.degree x
  have hmany : A.card ≤ 6 * U.card := many_high S (G.degree ·) t A.card
    ((le_max_left ..).trans ht) hmin hsize (fun x _ => Nat.zero_lt_one.trans (hd x)) hweight
  -- Work on the induced graph, where the high vertices retain their full degrees.
  let H : SimpleGraph A := G.induce (A : Set V)
  let T : Finset A := U.subtype (· ∈ A)
  have hc : T.card = U.card := card_restrict ((Finset.filter_subset _ _).trans hSA)
  have hT {x : A} (hx : x ∈ T) : (x : V) ∈ S ∧ t ^ 980 ≤ G.degree x :=
    Finset.mem_filter.mp (Finset.mem_subtype.mp hx)
  have hdeg (x : A) (hx : x ∈ T) : t ^ 980 ≤ H.degree x := by
    convert! (hT hx).2.trans_eq (degree_induce_of_neighborSet_subset (v := x) (hn x (hT hx).1)).symm
  obtain ⟨B, J, hBT, hB, hr, hg⟩ := hdense t ((le_max_right ..).trans ht) H T
    (by simpa only [Fintype.card_coe] using hmin) (by simpa only [Fintype.card_coe] using hmax)
    (by simpa only [Fintype.card_coe, hc] using hmany) hdeg
  simp only [Fintype.card_coe] at hB hg
  apply progress_of_induce (B := B) (J := J)
  · apply Finset.card_pos.mp
    have hpos : 0 < A.card := hs.card_pos.trans_le (Finset.card_le_card hSA)
    omega
  · exact fun x hx => hn x (hT (hBT hx)).1
  · exact hr
  · apply good_mono hg
    exact (show 50 * A.card ≤ 5000 * B.card by omega).trans
      (Nat.mul_le_mul_right _ (le_max_left ..))

end Research184
