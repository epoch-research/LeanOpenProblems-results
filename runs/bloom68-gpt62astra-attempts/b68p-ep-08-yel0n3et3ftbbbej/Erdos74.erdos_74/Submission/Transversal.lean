import Submission.Common

/-!
# A bounded certificate for hitting short odd closed walks

A failed search for a hitting set of size `k` has a witness tree of depth `k`:
its root is a missed walk, and each edge of that walk gives one branch in which
we have spent one deletion. Collecting the walks in this tree lets us test the
failure on a bounded set of vertices, even in an infinite graph.
-/

namespace Erdos74Proof

open SimpleGraph

/-- A bound on the number of vertices needed to witness failure of a repair. -/
def certBound (k L : ℕ) : ℕ := (L + 1) ^ (k + 1)

/-- If every budget-`k` set misses some eligible member of a family of sets of
size at most `L`, a bounded finite subfamily already has this property.
The predicate `P` records eligibility, including edges excluded higher in the tree. -/
private lemma finite_obstruction {ι α : Type*} (E : ι → Finset α) (k L : ℕ)
    (hsize : ∀ i, (E i).card ≤ L) (P : ι → Prop)
    (h : ∀ F : Finset α, F.card ≤ k → ∃ i, P i ∧ Disjoint (E i) F) :
    ∃ T : Finset ι, T.card ≤ (L + 1) ^ k ∧
      ∀ F : Finset α, F.card ≤ k → ∃ i ∈ T, P i ∧ Disjoint (E i) F := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨r, hr, _⟩ := h ∅ (by simp)
    refine ⟨{r}, by simp, fun F hF ↦ ?_⟩
    have : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    exact ⟨r, by simp, hr, by simp [this]⟩
  | succ k ih =>
    obtain ⟨r, hr, _⟩ := h ∅ (by simp)
    -- Spending one deletion on `e` leaves a budget of `k` and excludes `e`
    -- from all further witnesses along this branch.
    have branch (e : α) : ∃ T : Finset ι, T.card ≤ (L + 1) ^ k ∧
        ∀ F : Finset α, F.card ≤ k →
          ∃ i ∈ T, (P i ∧ e ∉ E i) ∧ Disjoint (E i) F := by
      apply ih (fun i ↦ P i ∧ e ∉ E i)
      intro F hF
      obtain ⟨i, hi, hd⟩ := h (insert e F)
        ((Finset.card_insert_le e F).trans (Nat.succ_le_succ hF))
      obtain ⟨he, hd'⟩ := Finset.disjoint_insert_right.mp hd
      exact ⟨i, ⟨hi, he⟩, hd'⟩
    choose T hTsize hT using branch
    refine ⟨insert r ((E r).biUnion T), ?_, ?_⟩
    · have hb := Finset.card_biUnion_le_card_mul (E r) T ((L + 1) ^ k) (fun e _ ↦ hTsize e)
      calc
        _ ≤ ((E r).biUnion T).card + 1 := Finset.card_insert_le ..
        _ ≤ L * (L + 1) ^ k + (L + 1) ^ k :=
          Nat.add_le_add (hb.trans (Nat.mul_le_mul_right _ (hsize r)))
            (one_le_pow₀ (by omega))
        _ = (L + 1) ^ (k + 1) := by rw [pow_succ', Nat.succ_mul]
    · intro F hF
      by_cases hd : Disjoint (E r) F
      · exact ⟨r, Finset.mem_insert_self .., hr, hd⟩
      · obtain ⟨e, her, heF⟩ := Finset.not_disjoint_iff.mp hd
        have herase : (F.erase e).card ≤ k := by
          rw [Finset.card_erase_of_mem heF]
          omega
        obtain ⟨i, hi, ⟨hPi, hei⟩, hdis⟩ := hT e (F.erase e) herase
        refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, her, hi⟩), hPi, ?_⟩
        exact Finset.insert_erase heF ▸ Finset.disjoint_insert_right.mpr ⟨hei, hdis⟩

private structure ShortLoop {V : Type*} (G : SimpleGraph V) (L : ℕ) where
  base : V
  walk : G.Walk base base
  short : walk.length ≤ L

/-- A proper two-coloring is only needed on the vertices supporting the loop. -/
private lemma even_of_colored_support {V : Type*} {H : SimpleGraph V} (s : Finset V)
    (c : V → Fin 2) (hc : ∀ ⦃a b⦄, a ∈ s → b ∈ s → H.Adj a b → c a ≠ c b)
    {x : V} (p : H.Walk x x) (hs : ∀ a ∈ p.support, a ∈ s) : Even p.length := by
  have hcol : (H.induce (s : Set V)).Colorable 2 :=
    ⟨Coloring.mk (fun a ↦ c a) (fun {a b} hab ↦ hc a.property b.property (induce_adj.mp hab))⟩
  have he := two_colorable_iff_forall_loop_even.mp hcol _ (p.induce (s : Set V) hs)
  have hl := congrArg Walk.length (p.map_induce (s := (s : Set V)) hs)
  rw [Walk.length_map] at hl
  exact hl ▸ he

/-- Local repairs on all sufficiently small vertex sets yield one set of at most
`k` edges meeting every odd closed walk of length at most `L`. -/
lemma shortEven_after_repairs {V : Type*} (G : SimpleGraph V) (k L : ℕ)
    (h : ∀ s : Finset V, s.card ≤ certBound k L → LocalRepair G s k) :
    ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ShortEven (G.deleteEdges (F : Set (Sym2 V))) L := by
  classical
  by_contra hn
  let E (w : ShortLoop G L) := w.walk.edges.toFinset
  have hsize (w : ShortLoop G L) : (E w).card ≤ L := calc
    (E w).card ≤ w.walk.edges.length := List.toFinset_card_le _
    _ = w.walk.length := w.walk.length_edges
    _ ≤ L := w.short
  have misses (F : Finset (Sym2 V)) (hF : F.card ≤ k) :
      ∃ w : ShortLoop G L, ¬ Even w.walk.length ∧ Disjoint (E w) F := by
    have hnF : ¬ ShortEven (G.deleteEdges (F : Set (Sym2 V))) L := fun he ↦ hn ⟨F, hF, he⟩
    simp only [ShortEven, not_forall] at hnF
    obtain ⟨x, p, hlen, hodd⟩ := hnF
    let w : ShortLoop G L :=
      ⟨x, p.mapLe (G.deleteEdges_le F), by simpa only [Walk.length_mapLe] using hlen⟩
    refine ⟨w, by simpa only [w, Walk.length_mapLe] using hodd, Finset.disjoint_left.mpr ?_⟩
    intro e he
    have hp : e ∈ p.edges := by
      simpa only [E, w, List.mem_toFinset, Walk.edges_mapLe_eq_edges] using he
    have hG := p.edges_subset_edgeSet hp
    rw [edgeSet_deleteEdges] at hG
    exact hG.2
  obtain ⟨T, hT, hmiss⟩ := finite_obstruction E k L hsize (fun w ↦ ¬ Even w.walk.length) misses
  let s := T.biUnion fun w ↦ w.walk.support.toFinset
  have hs : s.card ≤ certBound k L := calc
    s.card ≤ T.card * (L + 1) := by
      refine Finset.card_biUnion_le_card_mul T _ _ (fun w _ ↦ ?_)
      calc
        _ ≤ w.walk.support.length := List.toFinset_card_le _
        _ = w.walk.length + 1 := w.walk.length_support
        _ ≤ L + 1 := Nat.succ_le_succ w.short
    _ ≤ (L + 1) ^ k * (L + 1) := Nat.mul_le_mul_right _ hT
    _ = certBound k L := by rw [certBound, pow_succ]
  obtain ⟨F, hF, c, hc⟩ := h s hs
  obtain ⟨w, hw, hodd, hd⟩ := hmiss F hF
  let q := w.walk.toDeleteEdges (F : Set (Sym2 V))
    (fun _ he ↦ Finset.disjoint_left.mp hd (List.mem_toFinset.mpr he))
  have hsq : ∀ a ∈ q.support, a ∈ s := by
    intro a ha
    refine Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr ?_⟩
    simpa only [q, Walk.toDeleteEdges, Walk.support_transfer] using ha
  apply hodd
  simpa only [q, Walk.toDeleteEdges, Walk.length_transfer] using
    even_of_colored_support s c hc q hsq

end Erdos74Proof
