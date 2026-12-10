import Submission.ColoredLift.Assembly

/-!
# Exact original-edge ledger for auxiliary path families

Auxiliary vertices are actual original terminals through an injective map. A
`PathSystem` permits labels to equal terminals and to overlap arbitrarily.
Undirected footprints are shared by both orientations of an auxiliary edge.
The `represented` graph is exactly their union, and disjoint auxiliary pieces
have disjoint original resources when distinct footprints are disjoint.
-/

set_option maxHeartbeats 2000000

namespace TerminalCleanup

open SimpleGraph

variable {A V : Type*} {H K J : SimpleGraph A} {G : SimpleGraph V}
  {f : A → V} {L : Sym2 A → Finset V} {P : Sym2 A → Finset (Sym2 V)}

open scoped Classical in
/-- Graph edge counts are independent of the selected finite enumeration. -/
lemma edgeFinset_card_eq_ncard (Q : SimpleGraph A) [Fintype Q.edgeSet] :
    Q.edgeFinset.card = Q.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

open scoped Classical in
/-- Simple original paths with an orientation-independent exact footprint.
No separation between labels and terminals, and no label properness, is assumed. -/
structure PathSystem (H : SimpleGraph A) (G : SimpleGraph V) (f : A → V)
    (L : Sym2 A → Finset V) (P : Sym2 A → Finset (Sym2 V)) where
  injective : Function.Injective f
  path : ∀ {u v}, H.Adj u v → G.Walk (f u) (f v)
  isPath : ∀ {u v} (h : H.Adj u v), (path h).IsPath
  internal_mem : ∀ {u v} (h : H.Adj u v) {x}, x ∈ (path h).support →
    x ≠ f u → x ≠ f v → x ∈ L s(u, v)
  footprint : ∀ {u v} (h : H.Adj u v), (path h).edgeSet = (P s(u, v) : Set (Sym2 V))

open scoped Classical in
/-- The exact union of represented original resources, intersected with the
ambient graph. For a valid path system the intersection loses no edges. -/
def represented (G : SimpleGraph V) (K : SimpleGraph A)
    (P : Sym2 A → Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ e ∈ K.edgeSet, s(x, y) ∈ P e
  symm.symm x y h := ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
  loopless.irrefl x h := G.loopless.irrefl x h.1

open scoped Classical in
@[simp]
lemma represented_adj (x y : V) :
    (represented G K P).Adj x y ↔ G.Adj x y ∧ ∃ e ∈ K.edgeSet, s(x, y) ∈ P e :=
  Iff.rfl

open scoped Classical in
lemma represented_le : represented G K P ≤ G := fun _ _ h => h.1

open scoped Classical in
lemma represented_mono (h : K ≤ J) : represented G K P ≤ represented G J P := by
  rintro x y ⟨hxy, e, he, hp⟩
  exact ⟨hxy, e, edgeSet_mono h he, hp⟩

open scoped Classical in
@[simp]
lemma represented_sup (K J : SimpleGraph A) :
    represented G (K ⊔ J) P = represented G K P ⊔ represented G J P := by
  ext x y
  simp only [represented_adj, sup_adj, edgeSet_sup, Set.mem_union]
  aesop

open scoped Classical in
@[simp]
lemma represented_bot : represented G (⊥ : SimpleGraph A) P = ⊥ := by
  ext x y
  simp

open scoped Classical in
/-- Footprint-disjoint auxiliary graphs stay edge-disjoint after substitution.
Vertex disjointness is neither asserted nor used. -/
lemma represented_disjoint (hP : H.edgeSet.PairwiseDisjoint P)
    (hK : K ≤ H) (hJ : J ≤ H) (hdis : Disjoint K J) :
    Disjoint (represented G K P) (represented G J P) := by
  rw [← disjoint_edgeSet, Set.disjoint_left]
  intro z hz hz'
  induction z using Sym2.ind with
  | _ x y =>
    obtain ⟨_, e, he, hp⟩ := hz
    obtain ⟨_, e', he', hp'⟩ := hz'
    have hne : e ≠ e' := by
      intro heq
      exact Set.disjoint_left.mp (disjoint_edgeSet.mpr hdis) he (heq ▸ he')
    exact Finset.disjoint_left.mp (hP (edgeSet_mono hK he) (edgeSet_mono hJ he') hne) hp hp'

namespace PathSystem

variable (S : PathSystem H G f L P)

include S

open scoped Classical in
/-- Restriction keeps paths and their immutable original footprints. -/
def restrict (h : K ≤ H) : PathSystem K G f L P where
  injective := S.injective
  path h' := S.path (h h')
  isPath h' := S.isPath (h h')
  internal_mem h' := S.internal_mem (h h')
  footprint h' := S.footprint (h h')

open scoped Classical in
/-- Every stored resource is an actual original edge. -/
lemma footprint_subset {e : Sym2 A} (he : e ∈ H.edgeSet) :
    (P e : Set (Sym2 V)) ⊆ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [← S.footprint he]
    exact (S.path he).edges_subset_edgeSet

open scoped Classical in
/-- The represented graph contains precisely the original resources. -/
lemma edgeSet_represented (hK : K ≤ H) :
    (represented G K P).edgeSet = ⋃ e ∈ K.edgeSet, (P e : Set (Sym2 V)) := by
  ext z
  induction z using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, represented_adj, Set.mem_iUnion, Finset.mem_coe, exists_prop]
    constructor
    · exact And.right
    · rintro ⟨e, he, hp⟩
      exact ⟨S.footprint_subset (edgeSet_mono hK he) hp, e, he, hp⟩

open scoped Classical in
/-- Finite, exact version of the original resource ledger. -/
lemma edgeFinset_represented [Fintype A] [Fintype V] (hK : K ≤ H) :
    (represented G K P).edgeFinset = K.edgeFinset.biUnion P := by
  ext z
  simp only [mem_edgeFinset, S.edgeSet_represented hK, Set.mem_iUnion,
    Finset.mem_coe, Finset.mem_biUnion, exists_prop]

open scoped Classical in
/-- The number of resources in one token is at most its represented length. -/
lemma card_footprint_le {ell : ℕ}
    (hlen : ∀ {u v} (h : H.Adj u v), (S.path h).length ≤ ell)
    {e : Sym2 A} (he : e ∈ H.edgeSet) : (P e).card ≤ ell := by
  induction e using Sym2.ind with
  | _ u v =>
    have heq : P s(u, v) = (S.path he).edges.toFinset := by
      apply Finset.coe_injective
      rw [List.coe_toFinset, ← S.footprint he]
      rfl
    rw [heq]
    exact (List.toFinset_card_le _).trans (by simpa using hlen he)

open scoped Classical in
/-- Emit all resources singly; possible overlap only improves this bound. -/
lemma hasDecomposition_singletons [Fintype A] [Fintype V] {ell : ℕ}
    (hlen : ∀ {u v} (h : H.Adj u v), (S.path h).length ≤ ell) (hK : K ≤ H) :
    ColoredLift.HasDecomposition (represented G K P) (ell * K.edgeFinset.card) := by
  apply (ColoredLift.hasDecomposition_singleEdges _).mono
  rw [S.edgeFinset_represented hK]
  calc
    (K.edgeFinset.biUnion P).card ≤ ∑ e ∈ K.edgeFinset, (P e).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ K.edgeFinset, ell := Finset.sum_le_sum (fun e he =>
      S.card_footprint_le hlen (edgeSet_mono hK (mem_edgeFinset.mp he)))
    _ = ell * K.edgeFinset.card := by simp [Nat.mul_comm]

end PathSystem

open scoped Classical in
/-- Rebase a genuine original cycle onto exactly its resource graph. Isolated
ambient vertices are not included in the cycle piece. -/
lemma hasDecomposition_of_cycle [Fintype V] {C : G.Subgraph} {Q : SimpleGraph V}
    (hc : C.coe.Connected ∧ C.coe.IsRegularOfDegree 2) (he : Q.edgeSet = C.edgeSet) :
    ColoredLift.HasDecomposition Q 1 := by
  let C' : Q.Subgraph :=
    { verts := C.verts
      Adj := C.Adj
      adj_sub := by
        intro x y h
        change s(x, y) ∈ Q.edgeSet
        rw [he]
        exact h
      edge_vert := C.edge_vert
      symm := C.symm }
  have he' : C'.edgeSet = Q.edgeSet := he.symm
  have hc' : C'.coe.Connected ∧ C'.coe.IsRegularOfDegree 2 := by
    refine ⟨hc.1, ?_⟩
    intro u
    have hu := hc.2 ⟨u.val, u.property⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard] at hu ⊢
    exact hu
  refine ⟨{C'}, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro D hD
    have hD' : D = C' := Finset.mem_singleton.mp hD
    subst D
    exact Or.inl hc'
  · intro D hD E hE hne
    exact (hne ((Finset.mem_singleton.mp hD).trans (Finset.mem_singleton.mp hE).symm)).elim
  · simpa using he'

open scoped Classical in
/-- Remove exactly the auxiliary edges whose labels meet the actual terminals. -/
def clean (H : SimpleGraph A) (f : A → V) (L : Sym2 A → Finset V) : SimpleGraph A where
  Adj u v := H.Adj u v ∧ ∀ a, f a ∉ L s(u, v)
  symm.symm u v h := ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
  loopless.irrefl u h := H.loopless.irrefl u h.1

open scoped Classical in
lemma clean_le : clean H f L ≤ H := fun _ _ h => h.1

open scoped Classical in
lemma labels_avoid_clean {e : Sym2 A} (he : e ∈ (clean H f L).edgeSet)
    {x : V} (hx : x ∈ L e) : x ∉ Set.range f := by
  induction e using Sym2.ind with
  | _ u v =>
    rintro ⟨a, rfl⟩
    exact he.2 a hx

open scoped Classical in
/-- The mixed-role deletion costs at most one label class per actual terminal.
Labels may meet any terminals, not only the endpoints of their own token. -/
lemma dirty_card_le [Fintype A] {M : ℕ}
    (hclass : ∀ x : V, (H.edgeFinset.filter (fun e => x ∈ L e)).card ≤ M) :
    (H \ clean H f L).edgeFinset.card ≤ Fintype.card A * M := by
  have hsub : (H \ clean H f L).edgeFinset ⊆
      Finset.univ.biUnion (fun a : A => H.edgeFinset.filter (fun e => f a ∈ L e)) := by
    intro e he
    have he' := mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have hex : ∃ a, f a ∈ L s(u, v) := by
        by_contra hn
        push Not at hn
        exact he'.2 ⟨he'.1, hn⟩
      obtain ⟨a, ha⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
        Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he'.1, ha⟩⟩
  calc
    (H \ clean H f L).edgeFinset.card ≤
        (Finset.univ.biUnion (fun a : A => H.edgeFinset.filter (fun e => f a ∈ L e))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ a : A, (H.edgeFinset.filter (fun e => f a ∈ L e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : A, M := Finset.sum_le_sum (fun a _ => hclass (f a))
    _ = Fintype.card A * M := by simp

end TerminalCleanup
