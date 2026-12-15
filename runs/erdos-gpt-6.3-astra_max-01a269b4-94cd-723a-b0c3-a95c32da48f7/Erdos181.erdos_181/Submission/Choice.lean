import Submission.Bipartite

/-!
# Injective choices in a bipartite host

We record a sufficient condition using common neighbours of ordered tuples.
The sampling of rows is without replacement; the general restriction lemma
below counts the bad restrictions using transitivity of permutations.
-/

namespace Erdos181

open Finset Function

variable {U V T : Type*} [Fintype U] [Fintype V] [Fintype T]

private lemma count_test (e : U → V) [DecidableEq V]
    (hf : ∀ v w : V, #{u | e u = v} = #{u | e u = w}) (bad : Finset V) :
    Fintype.card V * #{u | e u ∈ bad} = #bad * Fintype.card U := by
  rcases isEmpty_or_nonempty V with h | hne
  · simp only [Fintype.card_eq_zero, zero_mul, (card_eq_zero.mpr (eq_empty_of_isEmpty bad))]
  let v₀ := Classical.choice hne
  have hk (b : Finset V) : #{u | e u ∈ b} = #b * #{u | e u = v₀} := by
    let s : Finset U := {u | e u ∈ b}
    have hs := sum_fiberwise_of_maps_to (s := s) (t := b) (g := e)
      (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ ↦ (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at hs
    rw [← hs]
    refine sum_const_nat ?_
    intro v hv
    rw [← hf v v₀]
    congr 1
    ext x
    simp only [s, mem_filter, mem_univ, true_and]
    grind
  have hu := hk univ
  simp only [mem_univ, filter_true, card_univ] at hu
  rw [hk, hu, mul_left_comm]

/-- The union bound for a family of individually uniform tests. -/
lemma avoid_uniform [Nonempty U] [DecidableEq V]
    (e : T → U → V) (hf : ∀ i v w, #{u | e i u = v} = #{u | e i u = w})
    (bad : Finset V) (hb : Fintype.card T * #bad < Fintype.card V) :
    ∃ u, ∀ i, e i u ∉ bad := by
  classical
  by_contra! h
  let B i : Finset U := {u | e i u ∈ bad}
  have hB : univ ⊆ univ.biUnion B := by
    intro u _
    obtain ⟨i,hi⟩ := h u
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have h1 : Fintype.card U ≤ ∑ i, #(B i) := by
    rw [← card_univ]
    exact (card_le_card hB).trans card_biUnion_le
  refine (Nat.mul_lt_mul_of_pos_right hb (Fintype.card_pos (α := U))).not_ge ?_
  calc
    Fintype.card V * Fintype.card U ≤ Fintype.card V * ∑ i, #(B i) := by gcongr
    _ = ∑ _ : T, #bad * Fintype.card U := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ count_test (e i) (hf i) bad)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_assoc]

variable {n : ℕ} {S : Type*} [Fintype S]

/-- Test an injection on prescribed ordered lists of distinct coordinates. -/
lemma avoid_restrictions [DecidableEq S] (hn : Fintype.card U ≤ Fintype.card S)
    (e : T → Fin n ↪ U) (bad : Finset (Fin n ↪ S))
    (hb : Fintype.card T * #bad < Fintype.card (Fin n ↪ S)) :
    ∃ u : U ↪ S, ∀ i, (e i).trans u ∉ bad := by
  classical
  have : Nonempty (U ↪ S) := Embedding.nonempty_of_card_le hn
  apply avoid_uniform (U := U ↪ S) (fun i u ↦ (e i).trans u) _ bad hb
  intro i v w
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair v w v.injective w.injective
  refine card_equiv (Equiv.embeddingCongr (Equiv.refl U) σ) ?_
  intro u
  simp only [mem_filter, mem_univ, true_and]
  have he : ∀ k, σ (v k) = w k := hσ
  have hw : (e i).trans (((Equiv.refl U).embeddingCongr σ) u) = w ↔
      ∀ k, σ (u (e i k)) = w k := Embedding.ext_iff
  rw [hw, Embedding.ext_iff]
  simp only [← he, Embedding.trans_apply, EmbeddingLike.apply_eq_iff_eq]

omit [Fintype V] in
/-- If each individual list has at least as many elements as there are lists,
we can choose distinct representatives. -/
lemma choose_large [DecidableEq V] (s : T → Finset V)
    (hs : ∀ t, Fintype.card T ≤ #(s t)) : ∃ (a : T ↪ V), ∀ t, a t ∈ s t := by
  have hh : ∀ w : Finset T, #w ≤ #(w.biUnion s) := by
    intro w
    rcases w.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    exact (card_le_univ w).trans <| (hs x).trans <| card_le_card <| subset_biUnion_of_mem s hx
  obtain ⟨a, ha, ha'⟩ := (all_card_le_biUnion_card_iff_exists_injective s).mp hh
  exact ⟨⟨a,ha⟩, ha'⟩

open Classical in
/-- Common neighbours in the column class. -/
noncomputable def cn (R : U → V → Prop) (u : Fin n → U) : Finset V :=
  {y | ∀ i, R (u i) y}

open Classical in
/-- Ordered bad tuples, allowing repetitions. -/
noncomputable def badTuples (R : U → V → Prop) (n : ℕ) (s : Finset U) :
    Finset (Fin n → U) := {u | (∀ i, u i ∈ s) ∧ #(cn R u) < 2 ^ n}

/-- Embedding criterion in terms of one set of candidate rows. -/
theorem double_of_few_bad (R : U → V → Prop) (s : Finset U) (hs : 2 ^ n ≤ #s)
    (hb : 2 ^ n * #(badTuples R n s) < (#s).descFactorial n) : HasDouble n R := by
  classical
  let ι : ↥s ↪ U := Function.Embedding.subtype _
  let b : Finset (Fin n ↪ ↥s) := {u | #(cn R (ι ∘ u)) < 2 ^ n}
  have h : #b ≤ #(badTuples R n s) := by
    refine card_le_card_of_injOn (fun u ↦ ι ∘ u) ?_ ?_
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, fun i ↦ (u i).property, (mem_filter.mp hu).2⟩
    · intro u _ v _ huv
      exact Function.Embedding.ext (fun i ↦ ι.injective (congrFun huv i))
  obtain ⟨u,hu⟩ := avoid_restrictions (S := ↥s) (by simpa using hs) star b (by
    rw [card_vertex, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h) hb)
  let a := u.trans ι
  let lists := fun v ↦ cn R (a ∘ star v)
  have hl : ∀ v, Fintype.card (Vertex n) ≤ #(lists v) := by
    intro v
    rw [card_vertex]
    by_contra! ht
    exact hu v (mem_filter.mpr ⟨mem_univ _, ht⟩)
  obtain ⟨c,hc⟩ := choose_large lists hl
  exact ⟨a, c, fun v i ↦ (mem_filter.mp (hc v)).2 i⟩

end Erdos181
