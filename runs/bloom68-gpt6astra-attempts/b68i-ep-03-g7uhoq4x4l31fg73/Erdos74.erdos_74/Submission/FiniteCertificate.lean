import Submission.GraphCore

/-!
# Bounded finite certificates for edge bipartization

If every deletion of fewer than `t` edges leaves a non-two-colorable restriction on at
most `L` vertices, then one restriction on at most `((L + 1)^2)^t` vertices already
requires at least `t` bad edges in every two-color assignment.

The proof branches over the ordered pairs of vertices of each small obstruction.
The induction counts bad edges outside a finite set of already chosen edges, so each
branch selected by a color assignment contributes a genuinely new bad edge.
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u
variable {V : Type u}

noncomputable section

/-- Restricting to a larger vertex set only adds edges. -/
theorem onSet_mono {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) :
    onSet G S ≤ onSet G T :=
  fun _ _ h => ⟨h.1, hST h.2.1, hST h.2.2⟩

/-- Adding edges only adds bad edges for a fixed assignment. -/
theorem badEdges_mono [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (p : V → Fin 2) : badEdges G p ⊆ badEdges H p := by
  classical
  intro e
  induction e using Sym2.inductionOn with
  | hf v w =>
      simp only [mem_badEdges]
      exact fun h => ⟨hGH h.1, h.2⟩

/-- An assignment becomes a proper coloring on deleting all its bad edges. -/
theorem colorable_deleteEdges_badEdges [Fintype V] (G : SimpleGraph V)
    (p : V → Fin 2) :
    (G.deleteEdges (badEdges G p : Set (Sym2 V))).Colorable 2 := by
  classical
  refine ⟨Coloring.mk p ?_⟩
  intro v w hvw hp
  obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hvw
  exact hnot ((mem_badEdges G p v w).2 ⟨hadj, hp⟩)

/-- Deleting `E` makes the graph two-colorable exactly when some assignment has
all its bad edges in `E`. No assumption that `E` consists of graph edges is needed. -/
theorem colorable_deleteEdges_iff_badEdges_subset [Fintype V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) :
    (G.deleteEdges (E : Set (Sym2 V))).Colorable 2 ↔
      ∃ p : V → Fin 2, badEdges G p ⊆ E := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨c, ?_⟩
    intro e
    induction e using Sym2.inductionOn with
    | hf v w =>
        intro he
        obtain ⟨hadj, heq⟩ := (mem_badEdges G c v w).1 he
        by_contra hnot
        exact c.valid (deleteEdges_adj.mpr ⟨hadj, hnot⟩) heq
  · rintro ⟨p, hp⟩
    refine ⟨Coloring.mk p ?_⟩
    intro v w hvw heq
    obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hvw
    exact hnot (hp ((mem_badEdges G p v w).2 ⟨hadj, heq⟩))

/-- The elementary cut formulation agrees with deleting at most `k` edges to
obtain a two-colorable graph. -/
theorem cutBound_iff_exists_deleteEdges_colorable [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    CutBound G k ↔ ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      (G.deleteEdges (E : Set (Sym2 V))).Colorable 2 := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨badEdges G p, hp, colorable_deleteEdges_badEdges G p⟩
  · rintro ⟨E, hE, hcolor⟩
    obtain ⟨p, hp⟩ := (colorable_deleteEdges_iff_badEdges_subset G E).1 hcolor
    exact ⟨p, (Finset.card_le_card hp).trans hE⟩

/-- Every two-color assignment has a monochromatic edge in a non-two-colorable graph. -/
theorem exists_monochromatic_adj_of_not_colorable (G : SimpleGraph V)
    (hG : ¬ G.Colorable 2) (p : V → Fin 2) :
    ∃ v w : V, G.Adj v w ∧ p v = p w := by
  classical
  by_contra h
  apply hG
  refine ⟨Coloring.mk p ?_⟩
  intro v w hvw hp
  exact h ⟨v, w, hvw, hp⟩

/-- An explicit bound for the number of vertices in a finite cut certificate.
The arguments are the required number of bad edges and the size of each obstruction. -/
def finiteCertificateBound (t L : ℕ) : ℕ := ((L + 1)^2)^t

/-- The bound absorbs one obstruction and at most `L²` recursive branches. -/
theorem finiteCertificateBound_succ (k L : ℕ) :
    L + L^2 * finiteCertificateBound k L ≤ finiteCertificateBound (k + 1) L := by
  unfold finiteCertificateBound
  rw [pow_succ ((L + 1)^2) k]
  have hpow : 1 ≤ ((L + 1)^2)^k := one_le_pow₀ (one_le_pow₀ (by omega))
  have hmul := Nat.mul_le_mul_left L hpow
  nlinarith

/-- The induction invariant: after forbidding `E`, the certificate forces `k`
additional bad edges. Branches are indexed by ordered vertex pairs; it is harmless
that some of these pairs are not edges or have already been forbidden. -/
private theorem finite_certificate_aux [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t L : ℕ)
    (hlocal : ∀ E : Finset (Sym2 V), E.card < t →
      ∃ T : Finset V, T.card ≤ L ∧
        ¬ (onSet (G.deleteEdges (E : Set (Sym2 V))) T).Colorable 2) :
    ∀ (k : ℕ) (E : Finset (Sym2 V)), E.card + k ≤ t →
      ∃ S : Finset V, S.card ≤ finiteCertificateBound k L ∧
        ∀ p : V → Fin 2, k ≤ (badEdges (onSet G S) p \ E).card := by
  classical
  intro k
  induction k with
  | zero =>
      intro E hE
      exact ⟨∅, by simp [finiteCertificateBound], fun _ => Nat.zero_le _⟩
  | succ k ih =>
      intro E hE
      obtain ⟨T, hT, hnot⟩ := hlocal E (by omega)
      have hchild : ∀ vw : V × V,
          ∃ S : Finset V, S.card ≤ finiteCertificateBound k L ∧
            ∀ p : V → Fin 2,
              k ≤ (badEdges (onSet G S) p \ insert s(vw.1, vw.2) E).card := by
        intro vw
        apply ih (insert s(vw.1, vw.2) E)
        have := Finset.card_insert_le s(vw.1, vw.2) E
        omega
      choose C hC hCp using hchild
      let S : Finset V := T ∪ (T.product T).biUnion C
      have hTS : T ⊆ S := Finset.subset_union_left
      have hCS : ∀ vw ∈ T.product T, C vw ⊆ S := by
        intro vw hvw v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨vw, hvw, hv⟩)
      refine ⟨S, ?_, ?_⟩
      · calc
          S.card ≤ T.card + ((T.product T).biUnion C).card := Finset.card_union_le _ _
          _ ≤ T.card + ∑ vw ∈ T.product T, (C vw).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ T.card + ∑ _vw ∈ T.product T, finiteCertificateBound k L :=
            Nat.add_le_add_left (Finset.sum_le_sum (fun vw _ => hC vw)) _
          _ = T.card + (T.card * T.card) * finiteCertificateBound k L := by simp
          _ ≤ L + L^2 * finiteCertificateBound k L := by
            rw [pow_two]
            gcongr
          _ ≤ finiteCertificateBound (k + 1) L := finiteCertificateBound_succ k L
      · intro p
        obtain ⟨v, w, hvw, hp⟩ :=
          exists_monochromatic_adj_of_not_colorable _ hnot p
        obtain ⟨hdel, hv, hw⟩ := hvw
        obtain ⟨hadj, hnotE⟩ := deleteEdges_adj.mp hdel
        have hvwT : (v, w) ∈ T.product T := Finset.mem_product.mpr ⟨hv, hw⟩
        let A : Finset (Sym2 V) :=
          badEdges (onSet G (C (v, w))) p \ insert s(v, w) E
        have heA : s(v, w) ∉ A := by simp [A]
        have hsub : insert s(v, w) A ⊆ badEdges (onSet G S) p \ E := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he
          · exact Finset.mem_sdiff.mpr
              ⟨(mem_badEdges (onSet G S) p v w).2
                ⟨⟨hadj, hTS hv, hTS hw⟩, hp⟩, hnotE⟩
          · obtain ⟨hebad, henot⟩ := Finset.mem_sdiff.mp he
            refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
            · exact badEdges_mono (onSet_mono (hCS (v, w) hvwT)) p hebad
            · intro heE
              exact henot (Finset.mem_insert_of_mem heE)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem heA] at hcard
        have hind : k ≤ A.card := hCp (v, w) p
        omega

/-- A bounded restriction forces at least `t` bad edges in every two-color assignment.
This stronger form does not require `t` or `L` to be positive. -/
theorem exists_finite_cut_certificate [Fintype V] (G : SimpleGraph V) (t L : ℕ)
    (hlocal : ∀ E : Finset (Sym2 V), E.card < t →
      ∃ T : Finset V, T.card ≤ L ∧
        ¬ (onSet (G.deleteEdges (E : Set (Sym2 V))) T).Colorable 2) :
    ∃ S : Finset V, S.card ≤ finiteCertificateBound t L ∧
      ∀ p : V → Fin 2, t ≤ (badEdges (onSet G S) p).card := by
  classical
  obtain ⟨S, hS, hbad⟩ := finite_certificate_aux G t L hlocal t ∅ (by simp)
  exact ⟨S, hS, fun p => by simpa using hbad p⟩

/-- Abstract finite obstruction extraction. If every deletion of fewer than `t`
edges leaves a non-two-colorable restriction on at most `L` vertices, then a single
restriction on at most `((L + 1)^2)^t` vertices has no cut with at most `t - 1` errors.
Only `t ≥ 1` is required; the assertion is valid for every `L`. -/
theorem finite_obstruction_extraction [Fintype V] (G : SimpleGraph V) (t L : ℕ)
    (ht : 1 ≤ t)
    (hlocal : ∀ E : Finset (Sym2 V), E.card < t →
      ∃ T : Finset V, T.card ≤ L ∧
        ¬ (onSet (G.deleteEdges (E : Set (Sym2 V))) T).Colorable 2) :
    ∃ S : Finset V, S.card ≤ finiteCertificateBound t L ∧
      ¬ CutBound (onSet G S) (t - 1) := by
  obtain ⟨S, hS, hbad⟩ := exists_finite_cut_certificate G t L hlocal
  refine ⟨S, hS, ?_⟩
  rintro ⟨p, hp⟩
  have := hbad p
  omega

end
end Erdos74Counterexample
