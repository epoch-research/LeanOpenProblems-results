import Submission.ConstraintKernel

/-! # Finite graph obstructions to small short-walk parity signatures

The generic bounded-support constraint kernel is specialized to all closed
walks of length at most `L`. Walk parity counts edge occurrences; the branching
support is the finite set of edges, so repeated edges cause no difficulty.
The resulting ground set is realized as an actual finite subgraph, and every
edge deletion making that subgraph bipartite has cardinality at least `d`.

This file is independent of `Submission.Spec`.
-/

open SimpleGraph

namespace GraphParityKernel27

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Parity counts occurrences of edges, not only their distinct support. -/
def walkParity (w : Sym2 V → ZMod 2) {a b : V} (p : G.Walk a b) : ZMod 2 :=
  (p.edges.map w).sum

open Classical in
/-- The binary indicator of a finite set of unordered vertex pairs. -/
noncomputable def indicator (D : Finset (Sym2 V)) (e : Sym2 V) : ZMod 2 :=
  if e ∈ D then 1 else 0

/-- Agreement on the edge support is enough to preserve walk parity. -/
theorem walkParity_congr {a b : V} (p : G.Walk a b)
    {w z : Sym2 V → ZMod 2} (h : ∀ e ∈ p.edges, w e = z e) :
    walkParity w p = walkParity z p := by
  unfold walkParity
  rw [List.map_congr_left h]

open Classical in
/-- Enlarging a candidate repairs a parity violation only by adding an edge
of the violating walk. No cycle or edge-nodup hypothesis is needed. -/
theorem violation_local {S T : Finset (Sym2 V)} {a : V}
    (p : G.Walk a a) (hST : S ⊆ T)
    (hS : walkParity (indicator S) p ≠ (p.length : ZMod 2))
    (hT : walkParity (indicator T) p = (p.length : ZMod 2)) :
    ∃ e ∈ p.edges.toFinset, e ∈ T ∧ e ∉ S := by
  classical
  by_contra hn
  push Not at hn
  have heq : walkParity (indicator S) p = walkParity (indicator T) p := by
    apply walkParity_congr p
    intro e he
    have hmem : e ∈ S ↔ e ∈ T :=
      ⟨fun hs => hST hs, fun ht => hn e (List.mem_toFinset.mpr he) ht⟩
    simp only [indicator, hmem]
  exact hS (heq.trans hT)

/-- A finite set solves all short closed-walk parity equations. -/
def ShortSignature (G : SimpleGraph V) (L : ℕ) (D : Finset (Sym2 V)) : Prop :=
  ∀ (a : V) (p : G.Walk a a), p.length ≤ L →
    walkParity (indicator D) p = (p.length : ZMod 2)

open Classical in
/-- The ground form of the parity kernel, with all ground edges belonging to
`G`. The ambient vertex type need not be finite. -/
theorem exists_parity_ground (G : SimpleGraph V) {L d : ℕ}
    (hno : ∀ D : Finset (Sym2 V), D.card < d → ¬ ShortSignature G L D) :
    ∃ X : Finset (Sym2 V), (↑X : Set (Sym2 V)) ⊆ G.edgeSet ∧
      X.card ≤ ∑ j ∈ Finset.range d, L ^ (j + 1) ∧
      ∀ T : Finset (Sym2 V), T.card < d →
        ∃ (a : V) (p : G.Walk a a), p.length ≤ L ∧
          p.edges.toFinset ⊆ X ∧
          walkParity (indicator T) p ≠ (p.length : ZMod 2) := by
  classical
  let I := (a : V) × {p : G.Walk a a // p.length ≤ L}
  let support (i : I) : Finset (Sym2 V) := i.2.1.edges.toFinset
  let bad (D : Finset (Sym2 V)) (i : I) : Prop :=
    walkParity (indicator D) i.2.1 ≠ (i.2.1.length : ZMod 2)
  have hrank (i : I) : (support i).card ≤ L := by
    exact (List.toFinset_card_le _).trans (by simpa using i.2.2)
  have hlocal (S T : Finset (Sym2 V)) (i : I)
      (hST : S ⊆ T) (hS : bad S i) (hT : ¬ bad T i) :
      ∃ e ∈ support i, e ∈ T ∧ e ∉ S :=
    violation_local i.2.1 hST hS (not_not.mp hT)
  have hfail (D : Finset (Sym2 V)) (hD : D.card < d) : ∃ i : I, bad D i := by
    have hn := hno D hD
    simp only [ShortSignature, not_forall] at hn
    obtain ⟨a, p, hp, hpar⟩ := hn
    exact ⟨⟨a, ⟨p, hp⟩⟩, hpar⟩
  obtain ⟨X, hXcard, hX⟩ := ConstraintKernel.exists_ground support bad hrank hlocal hfail
  let Y := X.filter (fun e => e ∈ G.edgeSet)
  refine ⟨Y, ?_, (Finset.card_filter_le _ _).trans hXcard, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro T hT
    obtain ⟨i, hiX, hi⟩ := hX T hT
    refine ⟨i.1, i.2.1, i.2.2, ?_, hi⟩
    intro e he
    exact Finset.mem_filter.mpr
      ⟨hiX he, i.2.1.edges_subset_edgeSet (List.mem_toFinset.mp he)⟩

/-- The monochromatic-edge signature of a binary vertex assignment. -/
def cutSignature (b : V → ZMod 2) : Sym2 V → ZMod 2 :=
  Sym2.lift ⟨fun a c => 1 + (b a + b c), by intros; ring⟩

@[simp] theorem cutSignature_mk (b : V → ZMod 2) (a c : V) :
    cutSignature b s(a, c) = 1 + (b a + b c) := rfl

/-- Binary cut signatures telescope along every walk. -/
theorem walkParity_cutSignature (b : V → ZMod 2) {a c : V} (p : G.Walk a c) :
    walkParity (cutSignature b) p = (p.length : ZMod 2) + (b a + b c) := by
  induction p with
  | nil => simp [walkParity, CharTwo.add_self_eq_zero]
  | @cons a v c hav p ih =>
      change cutSignature b s(a, v) + walkParity (cutSignature b) p = _
      rw [cutSignature_mk, ih]
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hv : b v + b v = 0 := CharTwo.add_self_eq_zero _
      linear_combination hv

theorem walkParity_cutSignature_closed (b : V → ZMod 2) (a : V) (p : G.Walk a a) :
    walkParity (cutSignature b) p = (p.length : ZMod 2) := by
  simp [walkParity_cutSignature, CharTwo.add_self_eq_zero]

theorem cutSignature_eq_one_iff (b : V → ZMod 2) (a c : V) :
    cutSignature b s(a, c) = 1 ↔ b a = b c := by
  simp only [cutSignature_mk, add_eq_left]
  constructor
  · intro h
    have hc : b c + b c = 0 := CharTwo.add_self_eq_zero _
    linear_combination h - hc
  · intro h
    rw [h]
    exact CharTwo.add_self_eq_zero _

open Classical in
/-- The actual monochromatic edges of a binary assignment, restricted to a
finite edge ground set. -/
noncomputable def badEdges (X : Finset (Sym2 V)) (b : V → ZMod 2) : Finset (Sym2 V) :=
  X.filter (fun e => cutSignature b e = 1)

/-- On the ground set, the bad-edge indicator is the cut signature. -/
theorem indicator_badEdges {X : Finset (Sym2 V)} (b : V → ZMod 2)
    {e : Sym2 V} (he : e ∈ X) : indicator (badEdges X b) e = cutSignature b e := by
  classical
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (cutSignature b e) with h0 | h1
  · simp [indicator, badEdges, he, h0]
  · simp [indicator, badEdges, he, h1]

/-- The finite edge ground set forces at least `d` monochromatic edges under
every binary vertex assignment. -/
theorem exists_cut_ground (G : SimpleGraph V) {L d : ℕ}
    (hno : ∀ D : Finset (Sym2 V), D.card < d → ¬ ShortSignature G L D) :
    ∃ X : Finset (Sym2 V), (↑X : Set (Sym2 V)) ⊆ G.edgeSet ∧
      X.card ≤ ∑ j ∈ Finset.range d, L ^ (j + 1) ∧
      ∀ b : V → ZMod 2, d ≤ (badEdges X b).card := by
  classical
  obtain ⟨X, hXedges, hXcard, hX⟩ := exists_parity_ground G hno
  refine ⟨X, hXedges, hXcard, ?_⟩
  intro b
  by_contra hn
  have hT : (badEdges X b).card < d := Nat.lt_of_not_ge hn
  obtain ⟨a, p, _hp, hpX, hbad⟩ := hX (badEdges X b) hT
  apply hbad
  calc
    walkParity (indicator (badEdges X b)) p = walkParity (cutSignature b) p := by
      apply walkParity_congr p
      intro e he
      exact indicator_badEdges b (hpX (List.mem_toFinset.mpr he))
    _ = _ := walkParity_cutSignature_closed b a p

open Classical in
/-- The finite set of endpoints of a finite edge ground set. -/
noncomputable def endpoints (X : Finset (Sym2 V)) : Finset V :=
  X.biUnion Sym2.toFinset

/-- The endpoint set has at most twice as many vertices as there are edges. -/
theorem endpoints_card_le (X : Finset (Sym2 V)) : (endpoints X).card ≤ 2 * X.card := by
  classical
  calc
    (endpoints X).card ≤ ∑ e ∈ X, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ X, 2 := by
      apply Finset.sum_le_sum
      intro e _
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = _ := by simp [Nat.mul_comm]

open Classical in
/-- The actual subgraph containing precisely the selected graph edges and
whose vertices are their endpoints. -/
noncomputable def edgeSubgraph (G : SimpleGraph V) (X : Finset (Sym2 V)) : G.Subgraph where
  verts := ↑(endpoints X)
  Adj a b := G.Adj a b ∧ s(a, b) ∈ X
  adj_sub h := h.1
  edge_vert {a b} h := by
    exact Finset.mem_biUnion.mpr ⟨s(a, b), h.2, by simp⟩
  symm.symm a b h := ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩

theorem edgeSubgraph_verts_finite (G : SimpleGraph V) (X : Finset (Sym2 V)) :
    (edgeSubgraph G X).verts.Finite := (endpoints X).finite_toSet

theorem edgeSubgraph_ncard_le (G : SimpleGraph V) (X : Finset (Sym2 V)) :
    (edgeSubgraph G X).verts.ncard ≤ 2 * X.card := by
  change (↑(endpoints X) : Set V).ncard ≤ _
  rw [Set.ncard_coe_finset]
  exact endpoints_card_le X

theorem edgeSubgraph_edgeSet (G : SimpleGraph V) (X : Finset (Sym2 V))
    (hX : (↑X : Set (Sym2 V)) ⊆ G.edgeSet) :
    (edgeSubgraph G X).edgeSet = ↑X := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    change (G.Adj a b ∧ s(a, b) ∈ X) ↔ s(a, b) ∈ X
    exact ⟨And.right, fun he => ⟨hX he, he⟩⟩

/-- A bipartizing deletion induces an ambient binary assignment whose
monochromatic ground edges all belong to the deletion set. -/
theorem exists_badEdges_subset_of_bipartite (G : SimpleGraph V)
    (X : Finset (Sym2 V)) (hX : (↑X : Set (Sym2 V)) ⊆ G.edgeSet)
    (E : Set (Sym2 V)) (hb : ((edgeSubgraph G X).deleteEdges E).coe.IsBipartite) :
    ∃ b : V → ZMod 2, (↑(badEdges X b) : Set (Sym2 V)) ⊆ E := by
  classical
  let A := edgeSubgraph G X
  let c : (A.deleteEdges E).coe.Coloring (Fin 2) := hb.some
  let b : V → ZMod 2 := fun v => if hv : v ∈ A.verts then
    (ZMod.finEquiv 2) (c ⟨v, hv⟩) else 0
  refine ⟨b, ?_⟩
  intro e he
  obtain ⟨heX, heone⟩ := Finset.mem_filter.mp he
  have heA : e ∈ A.edgeSet := by
    rw [edgeSubgraph_edgeSet G X hX]
    exact heX
  induction e using Sym2.ind with
  | _ v w =>
    by_contra heE
    have hadj : A.Adj v w := heA
    have hv : v ∈ A.verts := hadj.fst_mem
    have hw : w ∈ A.verts := hadj.snd_mem
    have hvw : (A.deleteEdges E).coe.Adj ⟨v, hv⟩ ⟨w, hw⟩ := ⟨hadj, heE⟩
    have heq : b v = b w := (cutSignature_eq_one_iff b v w).mp heone
    apply c.valid hvw
    apply (ZMod.finEquiv 2).injective
    simpa only [b, dif_pos hv, dif_pos hw] using heq

/-- Transport a ground-set binary-cut lower bound to the actual subgraph's
edge-bipartization lower bound. -/
theorem le_ncard_of_bipartite_delete (G : SimpleGraph V) {X : Finset (Sym2 V)}
    (hX : (↑X : Set (Sym2 V)) ⊆ G.edgeSet) {d : ℕ}
    (hcut : ∀ b : V → ZMod 2, d ≤ (badEdges X b).card)
    (E : Set (Sym2 V)) (hE : E.Finite)
    (hb : ((edgeSubgraph G X).deleteEdges E).coe.IsBipartite) : d ≤ E.ncard := by
  obtain ⟨b, hbE⟩ := exists_badEdges_subset_of_bipartite G X hX E hb
  calc
    d ≤ (badEdges X b).card := hcut b
    _ = (↑(badEdges X b) : Set (Sym2 V)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ E.ncard := Set.ncard_le_ncard hbE hE

/-- Failure of small short-walk signatures gives an actual finite subgraph
with the desired vertex bound and edge-bipartization lower bound. -/
theorem exists_finite_obstruction (G : SimpleGraph V) {L d : ℕ}
    (hno : ∀ D : Finset (Sym2 V), D.card < d → ¬ ShortSignature G L D) :
    ∃ A : G.Subgraph, A.verts.Finite ∧
      A.verts.ncard ≤ 2 * (∑ j ∈ Finset.range d, L ^ (j + 1)) ∧
      ∀ E : Set (Sym2 V), E.Finite → (A.deleteEdges E).coe.IsBipartite → d ≤ E.ncard := by
  obtain ⟨X, hXedges, hXcard, hcut⟩ := exists_cut_ground G hno
  refine ⟨edgeSubgraph G X, edgeSubgraph_verts_finite G X, ?_, ?_⟩
  · exact (edgeSubgraph_ncard_le G X).trans (Nat.mul_le_mul_left 2 hXcard)
  · exact le_ncard_of_bipartite_delete G hXedges hcut

open Classical in
/-- Deleting nonedges from a signature does not change any walk parity. -/
theorem walkParity_filter_edges (D : Finset (Sym2 V)) {a b : V} (p : G.Walk a b) :
    walkParity (indicator (D.filter (fun e => e ∈ G.edgeSet))) p =
      walkParity (indicator D) p := by
  classical
  apply walkParity_congr p
  intro e he
  have heG := p.edges_subset_edgeSet he
  simp only [indicator, Finset.mem_filter, heG, and_true]

/-- Restricting to actual graph edges preserves the short-signature property. -/
theorem no_signature_of_no_edge_signature (G : SimpleGraph V) {L d : ℕ}
    (hno : ∀ D : Finset (Sym2 V), (↑D : Set (Sym2 V)) ⊆ G.edgeSet →
      D.card < d → ¬ ShortSignature G L D) :
    ∀ D : Finset (Sym2 V), D.card < d → ¬ ShortSignature G L D := by
  classical
  intro D hD hsig
  let T := D.filter (fun e => e ∈ G.edgeSet)
  have hTG : (↑T : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hTcard : T.card < d := (Finset.card_filter_le _ _).trans_lt hD
  apply hno T hTG hTcard
  intro a p hp
  exact (walkParity_filter_edges D p).trans (hsig a p hp)

/-- Edge-restricted input and deletion-set output: the exact graph kernel.
No finiteness or decidability assumptions are imposed on the ambient graph. -/
theorem exists_subgraph_obstruction (G : SimpleGraph V) {L d : ℕ}
    (hno : ∀ D : Finset (Sym2 V), (↑D : Set (Sym2 V)) ⊆ G.edgeSet →
      D.card < d → ¬ ShortSignature G L D) :
    ∃ A : G.Subgraph, A.verts.Finite ∧
      A.verts.ncard ≤ 2 * (∑ j ∈ Finset.range d, L ^ (j + 1)) ∧
      ∀ E : Set (Sym2 V), E ⊆ A.edgeSet →
        (A.deleteEdges E).coe.IsBipartite → d ≤ E.ncard := by
  obtain ⟨X, hXedges, hXcard, hcut⟩ :=
    exists_cut_ground G (no_signature_of_no_edge_signature G hno)
  refine ⟨edgeSubgraph G X, edgeSubgraph_verts_finite G X, ?_, ?_⟩
  · exact (edgeSubgraph_ncard_le G X).trans (Nat.mul_le_mul_left 2 hXcard)
  · intro E hEA hb
    have hEX : E ⊆ (↑X : Set (Sym2 V)) := by
      rwa [edgeSubgraph_edgeSet G X hXedges] at hEA
    exact le_ncard_of_bipartite_delete G hXedges hcut E (X.finite_toSet.subset hEX) hb

/-- Contrapositive form: local bipartizing deletions below `d` yield a
signature of fewer than `d` actual graph edges solving every short closed
walk equation. -/
theorem exists_shortSignature_of_local_bipartization (G : SimpleGraph V) {L d : ℕ}
    (hlocal : ∀ A : G.Subgraph, A.verts.Finite →
      A.verts.ncard ≤ 2 * (∑ j ∈ Finset.range d, L ^ (j + 1)) →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.ncard < d ∧
        (A.deleteEdges E).coe.IsBipartite) :
    ∃ D : Finset (Sym2 V), (↑D : Set (Sym2 V)) ⊆ G.edgeSet ∧
      D.card < d ∧ ShortSignature G L D := by
  classical
  by_contra hn
  have hno : ∀ D : Finset (Sym2 V), (↑D : Set (Sym2 V)) ⊆ G.edgeSet →
      D.card < d → ¬ ShortSignature G L D := by
    intro D hDG hDd hsig
    exact hn ⟨D, hDG, hDd, hsig⟩
  obtain ⟨A, hAfin, hAcard, hA⟩ := exists_subgraph_obstruction G hno
  obtain ⟨E, hEA, hEcard, hEb⟩ := hlocal A hAfin hAcard
  exact Nat.not_lt_of_ge (hA E hEA hEb) hEcard

end GraphParityKernel27
