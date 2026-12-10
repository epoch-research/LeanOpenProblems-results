import FormalConjecturesUtil

/-!
# Uniform finite witnesses for bounded local bipartization

A bounded search tree gives a witness independently of the graph or its vertex type.
No characterization of bipartiteness by odd cycles is used.
-/

namespace E74

open SimpleGraph

universe u

/-- Every induced subgraph on at most `L` vertices is bipartite. -/
def LocalBip {V : Type u} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ L → (G.induce (S : Set V)).IsBipartite

/-- Size bound for a witness against bipartization by fewer than `t` edges. -/
def transversalBound (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => L + L ^ 2 * transversalBound L t

@[simp] theorem transversalBound_zero (L : ℕ) : transversalBound L 0 = 0 := rfl

@[simp] theorem transversalBound_succ (L t : ℕ) :
    transversalBound L (t + 1) = L + L ^ 2 * transversalBound L t := rfl

@[simp] theorem transversalBound_one (L : ℕ) : transversalBound L 1 = L := by
  simp [transversalBound]

theorem transversalBound_monotone (L : ℕ) : Monotone (transversalBound L) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      simpa only [transversalBound_succ] using
        Nat.add_le_add_left (Nat.mul_le_mul_left (L ^ 2) ih) L

theorem transversalBound_mono {L L' t t' : ℕ} (hL : L ≤ L') (ht : t ≤ t') :
    transversalBound L t ≤ transversalBound L' t' := by
  have h : transversalBound L t ≤ transversalBound L' t := by
    clear ht
    induction t with
    | zero => simp
    | succ t ih =>
        exact Nat.add_le_add hL (Nat.mul_le_mul (Nat.pow_le_pow_left hL 2) ih)
  exact h.trans (transversalBound_monotone L' ht)

theorem le_transversalBound {L t : ℕ} (ht : 0 < t) : L ≤ transversalBound L t := by
  simpa using transversalBound_monotone L (show 1 ≤ t by omega)

theorem budget_le_transversalBound {L : ℕ} (hL : 0 < L) (t : ℕ) :
    t ≤ transversalBound L t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hpow : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
      have hmul : transversalBound L t ≤ L ^ 2 * transversalBound L t :=
        Nat.le_mul_of_pos_left _ hpow
      rw [transversalBound_succ]
      omega

/-- For a positive local size, increasing the budget strictly increases the bound. -/
theorem transversalBound_strictMono {L : ℕ} (hL : 0 < L) :
    StrictMono (transversalBound L) := by
  apply strictMono_nat_of_lt_succ
  intro t
  induction t with
  | zero => simpa using hL
  | succ t ih =>
      simpa only [transversalBound_succ] using
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ih (pow_pos hL 2)) L

/-- In particular, the witness bound tends to infinity with the budget. -/
theorem transversalBound_tendsto {L : ℕ} (hL : 0 < L) :
    Filter.Tendsto (transversalBound L) Filter.atTop Filter.atTop :=
  (transversalBound_strictMono hL).tendsto_atTop

private theorem bipartite_induce_subset {V : Type u} {G : SimpleGraph V}
    {S T : Finset V} (hST : S ⊆ T) (hT : (G.induce (T : Set V)).IsBipartite) :
    (G.induce (S : Set V)).IsBipartite :=
  hT.of_hom (G.induceHomOfLE (fun _ hx => hST hx)).toHom

/-- Failure of a global deletion set has a uniformly bounded finite witness.
This includes budget zero, when the empty vertex set is already a witness. -/
theorem small_obstruction_of_no_transversal {V : Type u} (G : SimpleGraph V) (L t : ℕ)
    (h : ¬ ∃ E : Finset (Sym2 V), E.card < t ∧ LocalBip (G.deleteEdges E) L) :
    ∃ S : Finset V, S.card ≤ transversalBound L t ∧
      ∀ E : Finset (Sym2 V), E.card < t →
        ¬ ((G.deleteEdges E).induce (S : Set V)).IsBipartite := by
  classical
  induction t generalizing G with
  | zero =>
      exact ⟨∅, by simp, fun E hE => by omega⟩
  | succ t ih =>
      have hbad : ¬ LocalBip G L := by
        intro hgood
        apply h
        refine ⟨∅, by simp, ?_⟩
        simpa using hgood
      obtain ⟨S, hS, hbadS⟩ : ∃ S : Finset V, S.card ≤ L ∧
          ¬ (G.induce (S : Set V)).IsBipartite := by
        simpa only [LocalBip, not_forall, exists_prop] using hbad
      have hnext (e : Sym2 V) : ¬ ∃ E : Finset (Sym2 V), E.card < t ∧
          LocalBip ((G.deleteEdges {e}).deleteEdges E) L := by
        rintro ⟨E, hE, hgood⟩
        apply h
        refine ⟨insert e E, (Finset.card_insert_le _ _).trans_lt
          (Nat.succ_lt_succ hE), ?_⟩
        simpa only [SimpleGraph.deleteEdges_deleteEdges, Finset.coe_insert,
          Set.singleton_union] using hgood
      have hcert (e : Sym2 V) := ih (G.deleteEdges {e}) (hnext e)
      choose T hTcard hTbad using hcert
      let W : Finset V := S ∪ S.sym2.biUnion T
      have hScard : S.sym2.card ≤ L ^ 2 := by
        calc
          S.sym2.card ≤ (S ×ˢ S).card := by
            rw [Finset.sym2_eq_image]
            exact Finset.card_image_le
          _ = S.card * S.card := Finset.card_product _ _
          _ ≤ L * L := Nat.mul_le_mul hS hS
          _ = L ^ 2 := by ring
      have hWcard : W.card ≤ transversalBound L (t + 1) := by
        calc
          W.card ≤ S.card + (S.sym2.biUnion T).card := Finset.card_union_le _ _
          _ ≤ S.card + ∑ e ∈ S.sym2, (T e).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ L + ∑ _e ∈ S.sym2, transversalBound L t :=
            Nat.add_le_add hS (Finset.sum_le_sum fun e _ => hTcard e)
          _ = L + S.sym2.card * transversalBound L t := by simp
          _ ≤ L + L ^ 2 * transversalBound L t :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hScard) _
          _ = transversalBound L (t + 1) := rfl
      have hSW : S ⊆ W := Finset.subset_union_left
      have hTW (e : Sym2 V) (he : e ∈ S.sym2) : T e ⊆ W := by
        intro v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hv⟩)
      refine ⟨W, hWcard, ?_⟩
      intro F hF hFbip
      have hhit : ∃ e ∈ S.sym2, e ∈ F := by
        by_contra! hmiss
        have heq : (G.deleteEdges (F : Set (Sym2 V))).induce (S : Set V) =
            G.induce (S : Set V) := by
          ext a b
          simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
          exact and_iff_left (hmiss _ (Finset.mk_mem_sym2_iff.mpr
            ⟨a.property, b.property⟩))
        apply hbadS
        rw [← heq]
        exact bipartite_induce_subset hSW hFbip
      obtain ⟨e, heS, heF⟩ := hhit
      have hFcard : (F.erase e).card < t := by
        have := Finset.card_erase_add_one heF
        omega
      apply hTbad e (F.erase e) hFcard
      have heq : (G.deleteEdges {e}).deleteEdges (F.erase e) = G.deleteEdges F := by
        rw [SimpleGraph.deleteEdges_deleteEdges, Set.singleton_union,
          ← Finset.coe_insert, Finset.insert_erase heF]
      rw [heq]
      exact bipartite_induce_subset (hTW e heS) hFbip

/-- A uniform finite local-deletion hypothesis yields one deletion set working
simultaneously on every induced subgraph on at most `L` vertices.
No finiteness assumption on `V`, and no edge-set containment hypothesis, is needed. -/
theorem transversal_of_local_deletions {V : Type u} (G : SimpleGraph V) (L t : ℕ)
    (ht : 0 < t)
    (h : ∀ S : Finset V, S.card ≤ transversalBound L t →
      ∃ E : Finset (Sym2 V), E.card < t ∧
        ((G.deleteEdges E).induce (S : Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card < t ∧ LocalBip (G.deleteEdges E) L := by
  classical
  cases t with
  | zero => omega
  | succ t =>
      by_contra hn
      obtain ⟨S, hS, hbad⟩ := small_obstruction_of_no_transversal G L (t + 1) hn
      obtain ⟨E, hE, hbip⟩ := h S hS
      exact hbad E hE hbip

end E74
