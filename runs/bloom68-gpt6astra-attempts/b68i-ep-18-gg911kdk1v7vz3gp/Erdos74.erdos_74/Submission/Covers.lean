import FormalConjecturesUtil

/-!
# Bounded extraction of edge covers for small induced subgraphs

`SmallBipartite G a` means that every induced subgraph on at most `a` vertices
is bipartite. The main theorem `exists_smallBipartite_cover` turns individually
chosen edge deletions on sets of size at most `coverBound a k` into one set of
at most `k` deletions making `SmallBipartite G a` hold.

The proof branches on all unordered pairs in a small non-bipartite induced
subgraph. There are at most `a ^ 2` branches. No odd-cycle characterization,
finiteness of the ambient vertex type, or compactness theorem is used.
-/

namespace SimpleGraph

universe u

variable {V : Type u}

/-- Every induced subgraph on at most `a` vertices is bipartite. -/
def SmallBipartite (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∀ U : Finset V, U.card ≤ a → (G.induce (U : Set V)).IsBipartite

/-- A bound for a finite obstruction to an edge cover of size at most `k`. -/
def coverBound (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => a + a ^ 2 * coverBound a k

@[simp] theorem coverBound_zero (a : ℕ) : coverBound a 0 = a := rfl

@[simp] theorem coverBound_succ (a k : ℕ) :
    coverBound a (k + 1) = a + a ^ 2 * coverBound a k := rfl

lemma le_coverBound (a k : ℕ) : a ≤ coverBound a k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact Nat.le_add_right _ _

/-- Restrict a bipartite induced graph to a smaller finite vertex set. -/
lemma isBipartite_induce_of_finset_subset (G : SimpleGraph V)
    {U W : Finset V} (hUW : U ⊆ W)
    (hW : (G.induce (W : Set V)).IsBipartite) :
    (G.induce (U : Set V)).IsBipartite :=
  ⟨hW.some.comp (G.induceHomOfLE (show (U : Set V) ⊆ (W : Set V) from hUW)).toHom⟩

/-- The unordered pairs from a finite set, including diagonal pairs.
Including the diagonal keeps the cardinal estimate and branching elementary. -/
private noncomputable def coverPairs (U : Finset V) : Finset (Sym2 V) := by
  classical
  exact (U ×ˢ U).image (fun p => s(p.1, p.2))

private lemma mem_coverPairs {U : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) : s(x, y) ∈ coverPairs U := by
  classical
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

private lemma card_coverPairs_le {U : Finset V} {a : ℕ} (hU : U.card ≤ a) :
    (coverPairs U).card ≤ a ^ 2 := by
  classical
  calc
    (coverPairs U).card ≤ (U ×ˢ U).card := Finset.card_image_le
    _ = U.card * U.card := Finset.card_product _ _
    _ ≤ a * a := Nat.mul_le_mul hU hU
    _ = a ^ 2 := (pow_two a).symm

/-- If deleting `E` repairs a non-bipartite induced graph, `E` meets the
unordered pairs of its vertex set. The proof just reuses a coloring. -/
private lemma exists_mem_coverPairs_of_bipartite_delete (G : SimpleGraph V)
    (U : Finset V) (E : Finset (Sym2 V))
    (hbad : ¬ (G.induce (U : Set V)).IsBipartite)
    (hgood : ((G.deleteEdges (E : Set (Sym2 V))).induce (U : Set V)).IsBipartite) :
    ∃ e ∈ coverPairs U, e ∈ E := by
  classical
  by_contra! hdisjoint
  obtain ⟨C⟩ := hgood
  apply hbad
  refine ⟨Coloring.mk C ?_⟩
  intro x y hxy
  apply C.valid
  exact deleteEdges_adj.mpr
    ⟨hxy, hdisjoint _ (mem_coverPairs x.property y.property)⟩

private lemma exists_small_bad_of_no_cover (G : SimpleGraph V) (a k : ℕ)
    (hno : ¬ ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      SmallBipartite (G.deleteEdges (E : Set (Sym2 V))) a) :
    ∃ U : Finset V, U.card ≤ a ∧ ¬ (G.induce (U : Set V)).IsBipartite := by
  have hnsmall : ¬ SmallBipartite G a := by
    intro hsmall
    apply hno
    refine ⟨∅, by simp, ?_⟩
    simpa only [Finset.coe_empty, deleteEdges_empty] using hsmall
  simpa only [SmallBipartite, not_forall, Classical.not_imp, exists_prop] using hnsmall

/-- If no `k` edge deletions make all induced graphs on at most `a` vertices
bipartite, one finite set of at most `coverBound a k` vertices cannot be
bipartized by any `k` edge deletions.

The ambient vertex type is arbitrary; the deletion sets need not consist of
actual graph edges. -/
theorem exists_finset_obstruction_of_no_smallBipartite_cover
    (G : SimpleGraph V) (a k : ℕ)
    (hno : ¬ ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      SmallBipartite (G.deleteEdges (E : Set (Sym2 V))) a) :
    ∃ U : Finset V, U.card ≤ coverBound a k ∧
      ∀ E : Finset (Sym2 V), E.card ≤ k →
        ¬ ((G.deleteEdges (E : Set (Sym2 V))).induce (U : Set V)).IsBipartite := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨U, hU, hbad⟩ := exists_small_bad_of_no_cover G a 0 hno
    refine ⟨U, hU, ?_⟩
    intro E hE
    have hEempty : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)
    simpa only [hEempty, Finset.coe_empty, deleteEdges_empty] using hbad
  | succ k ih =>
    obtain ⟨U₀, hU₀, hbad₀⟩ := exists_small_bad_of_no_cover G a (k + 1) hno
    have hbranch (e : Sym2 V) :
        ∃ W : Finset V, W.card ≤ coverBound a k ∧
          ∀ E : Finset (Sym2 V), E.card ≤ k →
            ¬ (((G.deleteEdges {e}).deleteEdges (E : Set (Sym2 V))).induce
              (W : Set V)).IsBipartite := by
      apply ih (G.deleteEdges {e})
      rintro ⟨E, hE, hsmall⟩
      apply hno
      refine ⟨insert e E, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hE 1), ?_⟩
      simpa only [deleteEdges_deleteEdges, Set.singleton_union, Finset.coe_insert] using hsmall
    choose W hW hbadW using hbranch
    let A : Finset (Sym2 V) := coverPairs U₀
    let U : Finset V := U₀ ∪ A.biUnion W
    have hU₀U : U₀ ⊆ U := Finset.subset_union_left
    have hWU (e : Sym2 V) (he : e ∈ A) : W e ⊆ U := by
      intro v hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hv⟩)
    refine ⟨U, ?_, ?_⟩
    · calc
        U.card ≤ U₀.card + (A.biUnion W).card := Finset.card_union_le _ _
        _ ≤ a + A.card * coverBound a k :=
          Nat.add_le_add hU₀ (Finset.card_biUnion_le_card_mul A W _ (fun e _ => hW e))
        _ ≤ a + a ^ 2 * coverBound a k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_coverPairs_le hU₀)) a
        _ = coverBound a (k + 1) := rfl
    · intro F hF hgood
      have hgood₀ := isBipartite_induce_of_finset_subset
        (G.deleteEdges (F : Set (Sym2 V))) hU₀U hgood
      obtain ⟨e, heA, heF⟩ :=
        exists_mem_coverPairs_of_bipartite_delete G U₀ F hbad₀ hgood₀
      have herase : (F.erase e).card ≤ k := by
        have hcard := Finset.card_erase_add_one heF
        omega
      have hdelete : (G.deleteEdges {e}).deleteEdges (F.erase e : Set (Sym2 V)) =
          G.deleteEdges (F : Set (Sym2 V)) := by
        rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert,
          Finset.insert_erase heF]
      apply hbadW e (F.erase e) herase
      rw [hdelete]
      exact isBipartite_induce_of_finset_subset
        (G.deleteEdges (F : Set (Sym2 V))) (hWU e heA) hgood

/-- Either a cover of size at most `k` works on all small induced subgraphs,
or a bounded finite set witnesses that no such cover exists. -/
theorem smallBipartite_cover_or_obstruction (G : SimpleGraph V) (a k : ℕ) :
    (∃ E : Finset (Sym2 V), E.card ≤ k ∧
      SmallBipartite (G.deleteEdges (E : Set (Sym2 V))) a) ∨
    (∃ U : Finset V, U.card ≤ coverBound a k ∧
      ∀ E : Finset (Sym2 V), E.card ≤ k →
        ¬ ((G.deleteEdges (E : Set (Sym2 V))).induce (U : Set V)).IsBipartite) := by
  classical
  by_cases h : ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      SmallBipartite (G.deleteEdges (E : Set (Sym2 V))) a
  · exact Or.inl h
  · exact Or.inr (exists_finset_obstruction_of_no_smallBipartite_cover G a k h)

/-- Bounded local bipartizations yield one finite global edge-deletion set
which works on every induced subgraph on at most `a` vertices. -/
theorem exists_smallBipartite_cover (G : SimpleGraph V) (a k : ℕ)
    (hlocal : ∀ U : Finset V, U.card ≤ coverBound a k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (U : Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      SmallBipartite (G.deleteEdges (E : Set (Sym2 V))) a := by
  classical
  by_contra hno
  obtain ⟨U, hU, hbad⟩ := exists_finset_obstruction_of_no_smallBipartite_cover G a k hno
  obtain ⟨E, hE, hgood⟩ := hlocal U hU
  exact hbad E hE hgood

/-- The cover can additionally be required to contain only actual edges of
`G`, by discarding its nonedges. -/
theorem exists_smallBipartite_cover_subset_edgeSet (G : SimpleGraph V) (a k : ℕ)
    (hlocal : ∀ U : Finset V, U.card ≤ coverBound a k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (U : Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧ E.card ≤ k ∧
      SmallBipartite (G.deleteEdges (E : Set (Sym2 V))) a := by
  classical
  obtain ⟨E, hE, hsmall⟩ := exists_smallBipartite_cover G a k hlocal
  refine ⟨E.filter (fun e => e ∈ G.edgeSet), ?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · exact (Finset.card_filter_le _ _).trans hE
  · have hset : ((E.filter (fun e => e ∈ G.edgeSet)) : Set (Sym2 V)) =
        (E : Set (Sym2 V)) ∩ G.edgeSet := by
      ext e
      simp
    rw [hset, ← G.deleteEdges_eq_inter_edgeSet (E : Set (Sym2 V))]
    exact hsmall

end SimpleGraph
