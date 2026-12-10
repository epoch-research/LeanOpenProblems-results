import FormalConjecturesUtil

/-!
# Transversals for short odd walks

A bounded vertex set witnesses any failure to hit all short odd closed walks with `k` edges.
-/

namespace E74Proof

open SimpleGraph

/-- Vertex bound for a tree of short odd walks: the root uses at most `L + 1`
vertices, and there is one child for each of its at most `L` distinct edges. -/
def witnessSize (L k : ℕ) : ℕ :=
  match k with
  | 0 => L + 1
  | j + 1 => (L + 1) + L * witnessSize L j

variable {V : Type*}

private def ProperOn (G : SimpleGraph V) (S : Finset V) (D : Finset (Sym2 V))
    (c : V → Fin 2) : Prop :=
  ∀ {x y : V}, x ∈ S → y ∈ S → G.Adj x y → s(x,y) ∉ D → c x ≠ c y

private def LocalRepair (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∃ c : V → Fin 2, ProperOn G S D c

private def ShortRepair (G : SimpleGraph V) (L k : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ k ∧
    ∀ v (p : (G.deleteEdges (D : Set (Sym2 V))).Walk v v), p.length ≤ L → Even p.length

/-- If a local two-coloring works off `D`, every odd loop supported there hits `D`. -/
private theorem loop_hits_deletion {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hodd : ¬ Even p.length) {S : Finset V} {D : Finset (Sym2 V)} {c : V → Fin 2}
    (hs : ∀ x ∈ p.support, x ∈ S) (hc : ProperOn G S D c) :
    ∃ e ∈ p.edges, e ∈ D := by
  classical
  by_contra hmiss
  -- With no deleted edge the loop transfers to the graph of differently colored pairs.
  let H := (completeGraph (Fin 2)).comap c
  have hcol : H.Colorable 2 := ⟨Hom.comap c _⟩
  have hp : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | hf x y =>
      intro he
      exact hc (hs x (p.fst_mem_support_of_mem_edges he)) (hs y (p.snd_mem_support_of_mem_edges he))
        (p.adj_of_mem_edges he) (fun hd => hmiss ⟨_, he, hd⟩)
  exact hodd (by simpa only [Walk.length_transfer] using
    two_colorable_iff_forall_loop_even.mp hcol v (p.transfer H hp))

private theorem exists_bad_loop {G : SimpleGraph V} {L k : ℕ} (hbad : ¬ ShortRepair G L k) :
    ∃ (v : V) (p : G.Walk v v), p.length ≤ L ∧ ¬ Even p.length := by
  classical
  by_contra! hall
  apply hbad
  refine ⟨∅, by simp, ?_⟩
  rw [Finset.coe_empty, deleteEdges_empty]
  exact hall

/-- Failure of a global short-loop transversal is witnessed on a bounded vertex set. -/
private theorem bounded_obstruction (G : SimpleGraph V) (L k : ℕ) (hbad : ¬ ShortRepair G L k) :
    ∃ S : Finset V, S.card ≤ witnessSize L k ∧ ¬ LocalRepair G S k := by
  classical
  induction k generalizing G
  all_goals
    obtain ⟨v, p, hlen, hodd⟩ := exists_bad_loop hbad
    have hs : p.support.toFinset.card ≤ L + 1 := calc
      _ ≤ p.support.length := p.support.toFinset_card_le
      _ = p.length + 1 := p.length_support
      _ ≤ L + 1 := Nat.succ_le_succ hlen
  case zero =>
    refine ⟨p.support.toFinset, hs, ?_⟩
    rintro ⟨D, hD, c, hc⟩
    obtain ⟨e, _, heD⟩ := loop_hits_deletion p hodd (fun _ hx => List.mem_toFinset.mpr hx) hc
    have h0 : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    simp [h0] at heD
  case succ k ih =>
    -- Spending one deletion on `e` still leaves an obstruction for budget `k`.
    have child (e : Sym2 V) : ∃ T : Finset V, T.card ≤ witnessSize L k ∧
        ¬ LocalRepair (G.deleteEdges {e}) T k := by
      apply ih
      rintro ⟨F, hF, hOK⟩
      apply hbad
      refine ⟨insert e F, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hF), ?_⟩
      rw [Finset.coe_insert, ← Set.singleton_union, ← deleteEdges_deleteEdges]
      exact hOK
    choose T hcard hchild using child
    let E := p.edges.toFinset
    refine ⟨p.support.toFinset ∪ E.biUnion T, ?_, ?_⟩
    · have hE : E.card ≤ L := calc
        _ ≤ p.edges.length := p.edges.toFinset_card_le
        _ = p.length := p.length_edges
        _ ≤ L := hlen
      have hT := Finset.card_biUnion_le_card_mul E T (witnessSize L k) (fun e _ => hcard e)
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add hs (hT.trans (Nat.mul_le_mul_right _ hE)))
    · rintro ⟨D, hD, c, hc⟩
      have hroot : ∀ x ∈ p.support, x ∈ p.support.toFinset ∪ E.biUnion T :=
        fun _ hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
      obtain ⟨e, he, heD⟩ := loop_hits_deletion p hodd hroot hc
      have hsub : T e ⊆ p.support.toFinset ∪ E.biUnion T := fun _ hx =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hx⟩)
      -- On this child the same coloring works with `e` removed from the deletion set.
      apply hchild e
      refine ⟨D.erase e, ?_, c, ?_⟩
      · rw [Finset.card_erase_of_mem heD]
        omega
      · intro x y hx hy hxy hkeep
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hxy
        exact hc (hsub hx) (hsub hy) hadj (fun hd => hkeep (Finset.mem_erase.mpr ⟨hne, hd⟩))

/-- Local two-colorability after at most `k` deletions yields a single deletion set
of that size meeting every odd closed walk of length at most `L`. -/
theorem short_transversal {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ S : Finset V, S.card ≤ witnessSize L k → ∃ D : Finset (Sym2 V), D.card ≤ k ∧
      ∃ c : V → Fin 2, ∀ {x y : V}, x ∈ S → y ∈ S → G.Adj x y → s(x,y) ∉ D → c x ≠ c y) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧
      ∀ v (p : (G.deleteEdges (D : Set (Sym2 V))).Walk v v), p.length ≤ L → Even p.length := by
  classical
  by_contra hbad
  obtain ⟨S, hsize, hobs⟩ := bounded_obstruction G L k hbad
  exact hobs (h S hsize)

end E74Proof
