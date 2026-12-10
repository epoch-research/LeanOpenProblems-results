import Submission.Proof.ModelXi

/-! The selected quotient and the full padded quotient belong to the SAME R109
output. Added packets consist only of original isolated vertices. -/
open Finset
open scoped BigOperators
set_option maxHeartbeats 0

namespace TripleCore.GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J : SimpleGraph V) [DecidableRel J.Adj]

/-- The inclusion of selected packets into a padded family is injective. -/
def packetInclusion {P P' : Finset (Finset V)} (hsub : P ⊆ P') :
    {T // T ∈ P} ↪ {T // T ∈ P'} where
  toFun T := ⟨T.val, hsub T.property⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun T : {T // T ∈ P'} => T.val) he)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem packetInclusion_range {P P' : Finset (Finset V)} (hsub : P ⊆ P')
    (T : {T // T ∈ P'}) : T ∈ Set.range (packetInclusion hsub) ↔ T.val ∈ P := by
  constructor
  · rintro ⟨U, rfl⟩
    exact U.property
  · intro hT
    exact ⟨⟨T.val, hT⟩, rfl⟩

omit [Fintype V] in
/-- Any newly padded packet is an isolated vertex of the full quotient.
Completeness cannot be vacuous because every padded packet has three vertices. -/
theorem padded_quotient_new_isolated {P P' : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hdis' : (P' : Set (Finset V)).PairwiseDisjoint id)
    (hsub : P ⊆ P') (hthree' : ∀ T ∈ P', T.card = 3)
    (A : {T // T ∈ P'}) (hA : A.val ∉ P) (B : {T // T ∈ P'}) :
    ¬ (quotient (repair J P hdis) P').Adj A B := by
  intro hab
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.val.card by rw [hthree' _ A.property]; omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < B.val.card by rw [hthree' _ B.property]; omega)
  obtain ⟨C, hC, D, _, hxC, _, _, _⟩ := hab.2 x hx y hy
  have he : A.val = C := packet_eq_of_mem hdis' A.property (hsub hC) hx hxC
  exact hA (he ▸ hC)

omit [Fintype V] in
/-- The full quotient is obtained by adding only isolated packet vertices.
In particular the original weak Xi estimate is preserved with equality. -/
theorem Xi_padded_quotient {P P' : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hdis' : (P' : Set (Finset V)).PairwiseDisjoint id)
    (hsub : P ⊆ P') (hthree' : ∀ T ∈ P', T.card = 3) :
    Xi (quotient (repair J P hdis) P') = Xi (quotient (repair J P hdis) P) := by
  apply (Xi_isolated_extension (packetInclusion hsub) ?_ ?_).symm
  · intro A B
    change (_ ≠ _ ∧ _) ↔ (A ≠ B ∧ _)
    simp only [ne_eq, (packetInclusion hsub).injective.eq_iff]
    rfl
  · intro A hA B
    apply padded_quotient_new_isolated J hdis hdis' hsub hthree' A
    simpa only [packetInclusion_range] using hA

/-- The packet embedding plus the actual uncovered vertices is a bijection
onto the original V. Nothing is added, forgotten, or reused. -/
noncomputable def packetRemainderEquiv {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    (({T // T ∈ P} × Fin 3) ⊕ {x // x ∈ uncovered P}) ≃ V := by
  let f : (({T // T ∈ P} × Fin 3) ⊕ {x // x ∈ uncovered P}) → V :=
    Sum.elim (packetEmbedding hdis hthree) Subtype.val
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl ((packetEmbedding hdis hthree).injective he)
      | inr b =>
        change packetEmbedding hdis hthree a = b.val at he
        exfalso
        exact (mem_sdiff.mp b.property).2 (mem_covered.mpr
          ⟨a.1.val, a.1.property, he ▸ packetEmbedding_mem hdis hthree a.1 a.2⟩)
    | inr a =>
      cases b with
      | inl b =>
        change a.val = packetEmbedding hdis hthree b at he
        exfalso
        exact (mem_sdiff.mp a.property).2 (mem_covered.mpr
          ⟨b.1.val, b.1.property, he.symm ▸ packetEmbedding_mem hdis hthree b.1 b.2⟩)
      | inr b => exact congrArg Sum.inr (Subtype.ext he)
  · intro x
    by_cases hx : x ∈ covered P
    · obtain ⟨T, hT, hxT⟩ := mem_covered.mp hx
      obtain ⟨i, hi⟩ := packetEmbedding_surjective hdis hthree ⟨T,hT⟩ hxT
      exact ⟨Sum.inl (⟨T,hT⟩,i),hi⟩
    · exact ⟨Sum.inr ⟨x, mem_sdiff.mpr ⟨mem_univ x,hx⟩⟩,rfl⟩

/-- Full ordinary 3-blow-up plus ORIGINAL isolate remainder, for every order.
The reverse direction checks every clone corner, not just retained edge witnesses. -/
noncomputable def repairIsoWithRemainder {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    ((Finite713.blowup (quotient J P) 3) ⊕g (⊥ : SimpleGraph {x // x ∈ uncovered P})) ≃g
      repair J P hdis where
  toEquiv := packetRemainderEquiv hdis hthree
  map_rel_iff' := by
    rintro (⟨A,i⟩ | a) (⟨B,j⟩ | b)
    · exact (quotient_adj_iff J hdis hthree A B i j).symm
    · simp only [SimpleGraph.sum_adj, iff_false]
      exact fun h => uncovered_isolate hdis b.property _ h.symm
    · simp only [SimpleGraph.sum_adj, iff_false]
      exact uncovered_isolate hdis a.property _
    · change (repair J P hdis).Adj a.val b.val ↔ False
      exact iff_false_intro (uncovered_isolate hdis a.property _)

/-- Divisibility removes the remainder, not any original vertex. -/
theorem padded_card_exact {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (hrem : (uncovered P).card < 3) (hdiv : 3 ∣ Fintype.card V) :
    uncovered P = ∅ ∧ P.card = Fintype.card V / 3 := by
  have hr := padding_remainder hdis hthree hrem
  rw [Nat.mod_eq_zero_of_dvd hdiv] at hr
  have hn := original_vertex_count hdis hthree
  exact ⟨card_eq_zero.mp hr, by omega⟩

/-- Without a remainder, the ordinary packet coordinates cover every original vertex. -/
noncomputable def packetEquiv {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (hcover : uncovered P = ∅) : ({T // T ∈ P} × Fin 3) ≃ V := by
  apply Equiv.ofBijective (packetEmbedding hdis hthree)
  refine ⟨(packetEmbedding hdis hthree).injective, ?_⟩
  intro x
  have hx : x ∈ covered P := by
    by_contra hn
    have hu : x ∈ uncovered P := mem_sdiff.mpr ⟨mem_univ _,hn⟩
    simp only [hcover, Finset.notMem_empty] at hu
  obtain ⟨T,hT,hxT⟩ := mem_covered.mp hx
  obtain ⟨i,hi⟩ := packetEmbedding_surjective hdis hthree ⟨T,hT⟩ hxT
  exact ⟨(⟨T,hT⟩,i),hi⟩

/-- An actual graph isomorphism to a full three-blow-up, on the original V. -/
noncomputable def repairIso {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (hcover : uncovered P = ∅) :
    Finite713.blowup (quotient J P) 3 ≃g repair J P hdis where
  toEquiv := packetEquiv hdis hthree hcover
  map_rel_iff' := by
    rintro ⟨A,i⟩ ⟨B,j⟩
    exact (quotient_adj_iff J hdis hthree A B i j).symm

end TripleCore.GraphRepair
