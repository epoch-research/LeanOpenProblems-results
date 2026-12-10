import Mathlib

/-! # Fixed-size finite sampling and spanning restrictions

No independence approximation or limit is used: the inclusion factor for an
`r`-set in a uniform `k`-sample is exactly `k.choose r / n.choose r`.
-/

namespace NonFano
open Finset SimpleGraph

section Sampling
variable {α ι : Type*} [DecidableEq α]

/-- Some fixed-size sample retains at least the mean weight of the contained patterns.
Patterns may repeat, and all degenerate cases (including `k < r`) are allowed. -/
theorem exists_pattern_sample (A : Finset α) (I : Finset ι) (E : ι → Finset α) (w : ι → ℕ)
    (r k : ℕ) (hk : k ≤ A.card) (hE : ∀ i ∈ I, E i ⊆ A ∧ (E i).card = r) :
    ∃ T ⊆ A, T.card = k ∧ k.choose r * (∑ i ∈ I, w i) ≤
      A.card.choose r * ∑ i ∈ I with E i ⊆ T, w i := by
  classical
  let D := A.powersetCard k
  let W := fun T : Finset α => ∑ i ∈ I with E i ⊆ T, w i
  obtain ⟨T,hT,hmax⟩ := D.exists_max_image W (powersetCard_nonempty.mpr hk)
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
  refine ⟨T,hsub,hcard,?_⟩
  by_cases hrk : r ≤ k
  · have hc (i : ι) (hi : i ∈ I) : (D.filter (E i ⊆ ·)).card = (A.card-r).choose (k-r) := by
      obtain ⟨hs,he⟩ := hE i hi
      dsimp only [D]; rw [card_filter_powersetCard_subset _ _ _ hs (he.trans_le hrk), he]
    have hsum : (∑ U ∈ D, W U) = (A.card-r).choose (k-r) * ∑ i ∈ I, w i := by
      simp only [W, sum_filter]; rw [sum_comm, mul_sum]
      apply sum_congr rfl; intro i hi
      rw [← sum_filter, sum_const, smul_eq_mul, hc i hi]
    have hm : (A.card-r).choose (k-r) * ∑ i ∈ I, w i ≤ A.card.choose k * W T := by
      rw [← hsum, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum hmax
    apply Nat.le_of_mul_le_mul_left (c := A.card.choose k) _ (Nat.choose_pos hk)
    change _ ≤ A.card.choose k * (A.card.choose r * W T)
    calc
      _ = A.card.choose r * ((A.card-r).choose (k-r) * ∑ i ∈ I, w i) := by
        rw [← mul_assoc, Nat.choose_mul hrk, mul_assoc]
      _ ≤ A.card.choose r * (A.card.choose k * W T) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hrk)]

/-- A sample of `k` points retains at least the fraction `k/#A` of any weights. -/
theorem exists_weight_sample (A : Finset α) (w : α → ℕ) (k : ℕ) (hk : k ≤ A.card) :
    ∃ T ⊆ A, T.card = k ∧ k * (∑ x ∈ A, w x) ≤ A.card * ∑ x ∈ T, w x := by
  obtain ⟨T,hT,hk',hw⟩ := exists_pattern_sample A A (fun x => {x}) w 1 k hk <|
    fun i hi => ⟨singleton_subset_iff.mpr hi, card_singleton _⟩
  refine ⟨T,hT,hk',?_⟩
  simpa [singleton_subset_iff, filter_mem_eq_inter, inter_eq_right.mpr hT] using hw

end Sampling

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An induced `k`-vertex sample with at least the original unordered edge density,
in denominator-free form. -/
theorem exists_induced_sample (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ T : Finset V, T.card = k ∧ k.choose 2 * G.edgeFinset.card ≤
      (Fintype.card V).choose 2 * (G.induce (T : Set V)).edgeFinset.card := by
  obtain ⟨T,-,hT,hw⟩ := exists_pattern_sample univ G.edgeFinset (fun e => e.toFinset)
    (fun _ => 1) 2 k (by simpa using hk) (fun e he =>
      ⟨subset_univ _, G.card_toFinset_mem_edgeFinset ⟨e,he⟩⟩)
  refine ⟨T,hT,?_⟩
  simpa [card_filter_edgeFinset_toFinset_subset] using hw

/-- Spanning restriction: keep the edges induced on `S`, isolating the other vertices.
In particular trimming does not change the host order. -/
def onSet (S : Finset V) : SimpleGraph V where
  Adj x y := x ∈ S ∧ y ∈ S ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2.2⟩

instance (S : Finset V) : DecidableRel (onSet G S).Adj := fun x y =>
  inferInstanceAs (Decidable (x ∈ S ∧ y ∈ S ∧ G.Adj x y))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem onSet_adj {S : Finset V} {x y : V} :
    (onSet G S).Adj x y ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := Iff.rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem onSet_le (S : Finset V) : onSet G S ≤ G := fun _ _ h => h.2.2

theorem edgeFinset_onSet (S : Finset V) :
    (onSet G S).edgeFinset = G.edgeFinset.filter (fun e => e.toFinset ⊆ S) := by
  ext e; induction e using Sym2.inductionOn with
  | _ x y => simp [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]; tauto

/-- Spanning restriction and the ordinary induced graph have the same edge count. -/
theorem card_edges_onSet (S : Finset V) :
    (onSet G S).edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card := by
  rw [edgeFinset_onSet, card_filter_edgeFinset_toFinset_subset]

/-- Deleting a vertex set costs at most the sum of its degrees; no disjointness
of the incidence sets is assumed. -/
theorem card_edges_le_onSet_compl_add (S : Finset V) :
    G.edgeFinset.card ≤ (onSet G Sᶜ).edgeFinset.card + ∑ v ∈ S, G.degree v := by
  let U := S.biUnion fun v => G.incidenceFinset v
  have hsub : G.edgeFinset ⊆ (onSet G Sᶜ).edgeFinset ∪ U := by
    intro e he
    by_cases hi : e.toFinset ⊆ Sᶜ
    · apply mem_union_left; rw [edgeFinset_onSet]; exact mem_filter.mpr ⟨he,hi⟩
    · obtain ⟨v,hv,hv'⟩ := not_subset.mp hi
      refine mem_union_right _ (mem_biUnion.mpr ⟨v,by simpa using hv',?_⟩)
      rw [G.incidenceFinset_eq_filter]; exact mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hv⟩
  have hU : U.card ≤ ∑ v ∈ S, G.degree v := by
    simpa only [card_incidenceFinset_eq_degree] using (card_biUnion_le (s := S) (t := fun v => G.incidenceFinset v))
  exact ((card_le_card hsub).trans (card_union_le ..)).trans (Nat.add_le_add_left hU _)

/-- For a prescribed `S`, we can place a further `#S` vertices in `T` so that
`S ∪ T` captures a fraction of the entire degree mass of `S`. The sample is taken
from the whole host; possible overlap only improves the bound on `#(S ∪ T)`. -/
theorem exists_degree_sample (S : Finset V) :
    ∃ T : Finset V, T.card = S.card ∧ S.card * (∑ v ∈ S, G.degree v) ≤
      Fintype.card V * (2 * (onSet G (S ∪ T)).edgeFinset.card) := by
  let w := fun v => (S.filter (G.Adj v)).card
  have htotal : (∑ x, w x) = ∑ v ∈ S, G.degree v := by
    have hf (v : V) : univ.filter (G.Adj · v) = G.neighborFinset v := by
      ext x; simp [G.adj_comm x]
    calc
      _ = ∑ v ∈ S, (univ.filter (G.Adj · v)).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by simp [hf]
  obtain ⟨T,-,hT,h⟩ := exists_weight_sample univ w S.card (card_le_card (subset_univ S))
  rw [htotal, card_univ] at h
  refine ⟨T,hT,h.trans (Nat.mul_le_mul_left _ ?_)⟩
  let H := onSet G (S ∪ T)
  have hw (x : V) (hx : x ∈ T) : w x ≤ H.degree x := by
    change _ ≤ (H.neighborFinset x).card
    apply card_le_card; intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    exact (H.mem_neighborFinset x y).mpr ⟨mem_union_right _ hx, mem_union_left _ hy, ha⟩
  calc
    _ ≤ ∑ x ∈ T, H.degree x := sum_le_sum hw
    _ ≤ ∑ x, H.degree x := sum_le_sum_of_subset (subset_univ T)
    _ = _ := H.sum_degrees_eq_twice_card_edges

end NonFano
