import Submission.Common

/-! # Finite graph tools for almost regularization

Peeling vertices of low degree gives a minimum-degree core. For the maximum-degree
bound, separate off the high-degree vertices `A` and take an equipartition of the
whole vertex set. Every edge is inside the complement of `A`, or inside `A ∪ T`
for some part `T`. This replaces the usual sampling step by a finite cover.
-/

namespace Erdos571.Work.Regular

open SimpleGraph Finset

/-- A graph with more than `q` edges per vertex contains a nonempty subgraph of
minimum degree strictly greater than `q`. -/
theorem exists_core {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (he : q * Fintype.card V < #G.edgeFinset) :
    ∃ (U : Type) (_ : Fintype U) (J : SimpleGraph U) (_ : DecidableRel J.Adj),
      Nonempty U ∧ J ⊑ G ∧ q < J.minDegree := by
  classical
  have hn : 0 < Fintype.card V := by
    by_contra! hn
    have h := (lt_of_le_of_lt (Nat.zero_le _) he).trans_le (card_edgeFinset_le_card_choose_two (G := G))
    rw [Nat.eq_zero_of_le_zero hn] at h
    exact (by decide : ¬0 < (0 : ℕ).choose 2) h
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  by_cases hmin : q < G.minDegree
  · exact ⟨V, inferInstance, G, inferInstance, inferInstance, .rfl, hmin⟩
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  let s : Set V := {v}ᶜ
  have hs : Fintype.card s + 1 = Fintype.card V := by
    dsimp only [s]
    rw [Fintype.card_compl_set, Fintype.card_unique (α := ({v} : Set V))]
    omega
  have hdel : #(G.induce s).edgeFinset = #G.edgeFinset - G.degree v := by
    exact (card_edgeFinset_induce_compl_singleton G v).trans (card_edgeFinset_deleteIncidenceSet G v)
  have he' : q * Fintype.card s < #(G.induce s).edgeFinset := by
    rw [hdel]
    rw [← hs, Nat.mul_add_one] at he
    omega
  obtain ⟨U, iU, J, iJ, hne, hJG, hJ⟩ := exists_core (G.induce s) q he'
  exact ⟨U, iU, J, iJ, hne, hJG.trans ⟨Copy.induce G s⟩, hJ⟩
termination_by Fintype.card V
decreasing_by exact (Nat.lt_succ_self _).trans_eq hs

/-- Bound the number of edges incident to `A` by adjoining each part to `A`.
There is no need for `A` to be disjoint from the parts. -/
private theorem cover_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (P : Finpartition (univ : Finset V)) :
    #G.edgeFinset ≤ #(G.induce (Aᶜ : Finset V)).edgeFinset +
      ∑ T ∈ P.parts, #(G.induce (↑(A ∪ T) : Set V)).edgeFinset := by
  classical
  let E (S : Finset V) := G.edgeFinset.filter (fun e => e.toFinset ⊆ S)
  have cardE (S : Finset V) : #(E S) = #(G.induce (↑S : Set V)).edgeFinset :=
    card_filter_edgeFinset_toFinset_subset S
  have hsub : G.edgeFinset ⊆ E Aᶜ ∪ P.parts.biUnion (fun T => E (A ∪ T)) := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      by_cases hx : x ∈ A
      · obtain ⟨T, hT, hyT⟩ := P.exists_mem (mem_univ y)
        exact mem_union_right _ (mem_biUnion.mpr ⟨T, hT, mem_filter.mpr
          ⟨he, by simp [Sym2.toFinset_mk_eq, insert_subset_iff, hx, hyT]⟩⟩)
      by_cases hy : y ∈ A
      · obtain ⟨T, hT, hxT⟩ := P.exists_mem (mem_univ x)
        exact mem_union_right _ (mem_biUnion.mpr ⟨T, hT, mem_filter.mpr
          ⟨he, by simp [Sym2.toFinset_mk_eq, insert_subset_iff, hy, hxT]⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨he, by simp [Sym2.toFinset_mk_eq, insert_subset_iff, hx, hy]⟩)
  calc
    #G.edgeFinset ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ #(E Aᶜ) + ∑ T ∈ P.parts, #(E (A ∪ T)) := Nat.add_le_add_left card_biUnion_le _
    _ = _ := by simp only [cardE]

/-- One regularization step. Either some set of at most `n/t` vertices spans
at least `e/(6*t)` edges, or the low-degree vertices alone have more than `q`
edges per vertex and maximum degree at most `12*t*(q+1)`, for `q = ⌊e/(2n)⌋`. -/
theorem regular_step {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 0 < t) (hn : 3*t ≤ Fintype.card V) :
    let q := #G.edgeFinset / (2 * Fintype.card V)
    ∃ S : Finset V,
      (t * #S ≤ Fintype.card V ∧ #G.edgeFinset ≤ (6*t) * #(G.induce (↑S : Set V)).edgeFinset) ∨
      (q * #S < #(G.induce (↑S : Set V)).edgeFinset ∧
        (G.induce (↑S : Set V)).maxDegree ≤ 12*t*(q+1)) := by
  classical
  let n := Fintype.card V
  let e := #G.edgeFinset
  let q := e / (2*n)
  let r := 3*t
  have hr : 0 < r := by dsimp [r]; positivity
  have hrn : r ≤ n := hn
  have hnpos : 0 < n := hr.trans_le hrn
  have he : e < 2*n*(q+1) := Nat.lt_mul_div_succ _ (by positivity : 0 < 2*n)
  let A : Finset V := univ.filter (fun v => 4*r*(q+1) < G.degree v)
  have hmass : #A * (4*r*(q+1)) ≤ 2*e := calc
    #A * (4*r*(q+1)) = ∑ _ ∈ A, 4*r*(q+1) := by simp
    _ ≤ ∑ v ∈ A, G.degree v := sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v, G.degree v := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2*e := G.sum_degrees_eq_twice_card_edges
  have ha : r * #A ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := 4*(q+1)) _ (by positivity)
    calc
      r * #A * (4*(q+1)) = #A * (4*r*(q+1)) := by ring
      _ ≤ 2*e := hmass
      _ ≤ 2*(2*n*(q+1)) := by omega
      _ = n * (4*(q+1)) := by ring
  obtain ⟨P, hP, hPc⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset V)
    hr.ne' (by simpa [n] using hrn)
  let E (S : Finset V) := #(G.induce (↑S : Set V)).edgeFinset
  obtain ⟨T, hT, hbest⟩ := P.parts.exists_max_image (fun B => E (A ∪ B))
    (card_pos.mp (hPc ▸ hr))
  have hcover : e ≤ E Aᶜ + r * E (A ∪ T) := calc
    e ≤ E Aᶜ + ∑ B ∈ P.parts, E (A ∪ B) := cover_edges G A P
    _ ≤ E Aᶜ + ∑ _ ∈ P.parts, E (A ∪ T) := Nat.add_le_add_left (sum_le_sum hbest) _
    _ = _ := by simp [hPc]
  by_cases hconc : e ≤ 2*r*E (A ∪ T)
  · refine ⟨A ∪ T, Or.inl ⟨?_, by simpa only [r, ← Nat.mul_assoc, Nat.reduceMul] using hconc⟩⟩
    have hpart : #T ≤ n / r + 1 := by
      simpa only [card_univ, hPc] using hP.card_part_le_average_add_one hT
    have hTn : r * #T ≤ 2*n := calc
      _ ≤ r * (n / r + 1) := Nat.mul_le_mul_left _ hpart
      _ ≤ 2*n := by rw [Nat.mul_add_one]; have := Nat.mul_div_le n r; omega
    have hsize : r * #(A ∪ T) ≤ 3*n := calc
      _ ≤ r * (#A + #T) := Nat.mul_le_mul_left _ (card_union_le _ _)
      _ ≤ 3*n := by rw [Nat.mul_add]; omega
    exact Nat.le_of_mul_le_mul_left (c := 3) (by simpa only [r, mul_assoc] using hsize) (by decide)
  · have hsum : 2 * (r * E (A ∪ T)) < e := by rwa [← mul_assoc, ← not_le]
    have hlow : e < 2 * E Aᶜ := by omega
    refine ⟨Aᶜ, Or.inr ⟨?_, ?_⟩⟩
    · have hq : 2 * (q*n) ≤ e := by
        simpa only [mul_left_comm, mul_comm n q, mul_assoc] using Nat.div_mul_le_self e (2*n)
      have hqn : q * #Aᶜ ≤ q * n := Nat.mul_le_mul_left _ (card_le_univ _)
      change q * #Aᶜ < E Aᶜ
      omega
    · apply maxDegree_le_of_forall_degree_le
      intro v
      have hdeg := (Copy.induce G (↑(Aᶜ) : Set V)).degree_le v
      have hv : (v : V) ∉ A := mem_compl.mp v.property
      have hcap : G.degree (v : V) ≤ 4*r*(q+1) := by
        simpa [A, not_lt] using hv
      change (G.induce (↑(Aᶜ) : Set V)).degree v ≤ G.degree (v : V) at hdeg
      change _ ≤ 12*t*(q+1)
      exact hdeg.trans (by simpa only [r, ← Nat.mul_assoc, Nat.reduceMul] using hcap)

end Erdos571.Work.Regular
