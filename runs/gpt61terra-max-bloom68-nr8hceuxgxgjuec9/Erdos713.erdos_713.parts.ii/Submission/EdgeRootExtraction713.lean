import Mathlib

/-!
# Finite fixed-witness extraction

Independent of `Submission.Spec`. This is the half-density sampling step of
§6 of ClonePhase713: each item prescribes Boolean values on a bounded set of
vertices. A single vertex selection simultaneously satisfies a constant
fraction of the prescriptions. In the edge application the prescribed values
are true on its endpoints and false on its fixed blocker set. The rooted-copy
hitting hypothesis below is assumed, not derived from an edge gluing; these
results do not settle Problem 713.
-/

open scoped BigOperators
namespace EdgeRootExtraction713

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- All vertex selections agreeing with the prescription on `s`. -/
def assignments (s : Finset V) (t : V → Bool) : Finset (V → Bool) :=
  Fintype.piFinset (fun v => if v ∈ s then {t v} else Finset.univ)

@[simp] theorem mem_assignments (s : Finset V) (t f : V → Bool) :
    f ∈ assignments s t ↔ ∀ v ∈ s, f v = t v := by
  classical
  simp only [assignments, Fintype.mem_piFinset]
  constructor
  · intro h v hv
    have hh := h v
    simpa [hv] using hh
  · intro h v
    by_cases hv : v ∈ s
    · simpa [hv] using h v hv
    · simp [hv]

/-- Fixing `k` coordinates retains exactly one in `2^k` assignments, in a
multiplication-only form valid even for empty types. -/
theorem assignments_card (s : Finset V) (t : V → Bool) :
    2 ^ s.card * (assignments s t).card = Fintype.card (V → Bool) := by
  classical
  rw [assignments, Fintype.card_piFinset, Fintype.card_fun]
  have hp : (∏ v : V, (if v ∈ s then 2 else 1 : ℕ)) = 2 ^ s.card := by
    rw [Finset.prod_ite_mem]
    simp
  rw [← hp, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _v : V, (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : v ∈ s <;> simp [hv]
    _ = _ := by simp

/-- The items whose prescriptions are satisfied by a given selection. -/
def retained (items : Finset E) (s : E → Finset V) (t : E → V → Bool)
    (f : V → Bool) : Finset E := by
  classical
  exact items.filter (fun e => f ∈ assignments (s e) (t e))

/-- Simultaneously satisfy at least a `2^(-k)` fraction of an arbitrary finite
family of compatible partial Boolean assignments, each involving at most `k`
vertices. Compatibility is only needed within each assignment; different
items may prescribe contradictory values. -/
theorem exists_many_assignments (items : Finset E) (s : E → Finset V)
    (t : E → V → Bool) (k : ℕ) (hk : ∀ e ∈ items, (s e).card ≤ k) :
    ∃ f : V → Bool, items.card ≤ 2 ^ k * (retained items s t f).card := by
  classical
  have hpoint (e : E) (he : e ∈ items) :
      Fintype.card (V → Bool) ≤ 2 ^ k *
        (∑ f : V → Bool, if f ∈ assignments (s e) (t e) then 1 else 0 : ℕ) := by
    have hcount : (∑ f : V → Bool, if f ∈ assignments (s e) (t e) then 1 else 0 : ℕ) =
        (assignments (s e) (t e)).card := by
      rw [← Finset.card_filter]
      congr 1
      ext f
      simp
    rw [hcount, ← assignments_card (s e) (t e)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (hk e he))
  have hsum : (∑ _f : V → Bool, items.card) ≤
      ∑ f : V → Bool, 2 ^ k * (retained items s t f).card := by
    calc
      _ = ∑ _e ∈ items, Fintype.card (V → Bool) := by simp [mul_comm]
      _ ≤ ∑ e ∈ items, 2 ^ k *
          (∑ f : V → Bool, if f ∈ assignments (s e) (t e) then 1 else 0 : ℕ) := by
        exact Finset.sum_le_sum hpoint
      _ = ∑ f : V → Bool, 2 ^ k * (retained items s t f).card := by
        calc
          _ = ∑ e ∈ items, ∑ f : V → Bool, 2 ^ k *
              (if f ∈ assignments (s e) (t e) then 1 else 0 : ℕ) := by
            simp only [Finset.mul_sum]
          _ = ∑ f : V → Bool, ∑ e ∈ items, 2 ^ k *
              (if f ∈ assignments (s e) (t e) then 1 else 0 : ℕ) := Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro f _
            rw [retained, Finset.card_filter, Finset.mul_sum]
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨f, hf⟩

/-- The vertices selected by a Boolean assignment. -/
def selectedVertices (f : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => f v = true)

omit [DecidableEq V] in
@[simp] theorem mem_selectedVertices (f : V → Bool) (v : V) :
    v ∈ selectedVertices f ↔ f v = true := by
  simp [selectedVertices]

/-- With a fixed blocker for each unordered host edge, a single vertex set
retains a `2^(-(h+2))` fraction of the given edges. An edge is retained only
if both of its endpoints are selected and no vertex in its blocker is. -/
theorem exists_vertex_selection (G : SimpleGraph V) (edges : Finset (Sym2 V))
    (blocker : Sym2 V → Finset V) (h : ℕ)
    (hedges : ∀ e ∈ edges, e ∈ G.edgeSet)
    (hsize : ∀ e ∈ edges, (blocker e).card ≤ h)
    (hdisj : ∀ e ∈ edges, Disjoint e.toFinset (blocker e)) :
    ∃ (S : Finset V) (K : Finset (Sym2 V)),
      K ⊆ edges ∧
      (∀ e ∈ K, e.toFinset ⊆ S ∧ Disjoint (blocker e) S) ∧
      edges.card ≤ 2 ^ (h + 2) * K.card := by
  classical
  let s : Sym2 V → Finset V := fun e => e.toFinset ∪ blocker e
  let t : Sym2 V → V → Bool := fun e v => decide (v ∈ e.toFinset)
  have hs (e : Sym2 V) (he : e ∈ edges) : (s e).card ≤ h + 2 := by
    have hc : e.toFinset.card = 2 :=
      Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hedges e he))
    have hu := Finset.card_union_le e.toFinset (blocker e)
    have hb := hsize e he
    dsimp [s]
    omega
  obtain ⟨f, hf⟩ := exists_many_assignments edges s t (h + 2) hs
  refine ⟨selectedVertices f, retained edges s t f, ?_, ?_, hf⟩
  · intro e he
    exact (Finset.mem_filter.mp he).1
  · intro e he
    have heE : e ∈ edges := (Finset.mem_filter.mp he).1
    have hass : f ∈ assignments (s e) (t e) := (Finset.mem_filter.mp he).2
    have hall := (mem_assignments _ _ _).mp hass
    constructor
    · intro v hv
      have hv' : v ∈ s e := Finset.mem_union_left _ hv
      have hfv := hall v hv'
      change f v = decide (v ∈ e.toFinset) at hfv
      apply (mem_selectedVertices f v).2
      simpa [hv] using hfv
    · apply Finset.disjoint_left.mpr
      intro v hvB hvS
      have hn : v ∉ e.toFinset := by
        intro hv
        exact (Finset.disjoint_left.mp (hdisj e heE)) hv hvB
      have hv' : v ∈ s e := Finset.mem_union_right _ hvB
      have hfv := hall v hv'
      change f v = decide (v ∈ e.toFinset) at hfv
      have htrue := (mem_selectedVertices f v).1 hvS
      simp [hn, htrue] at hfv

open scoped Classical in
/-- Finite graph blocker extraction. The graph `H` is spanning on the original
vertex type; its only edges are retained edges from `edges`, and all of those
edges have both endpoints in `S` and blockers disjoint from `S`. -/
theorem exists_spanning_blocker_extraction (G : SimpleGraph V)
    (edges : Finset (Sym2 V))
    (blocker : Sym2 V → Finset V) (h : ℕ)
    (hedges : ∀ e ∈ edges, e ∈ G.edgeSet)
    (hsize : ∀ e ∈ edges, (blocker e).card ≤ h)
    (hdisj : ∀ e ∈ edges, Disjoint e.toFinset (blocker e)) :
    ∃ (S : Finset V) (H : SimpleGraph V),
      H ≤ G ∧ H.edgeFinset ⊆ edges ∧
      (∀ e ∈ H.edgeFinset, e.toFinset ⊆ S ∧ Disjoint (blocker e) S) ∧
      edges.card ≤ 2 ^ (h + 2) * H.edgeFinset.card := by
  classical
  obtain ⟨S, K, hKE, hK, hbound⟩ :=
    exists_vertex_selection G edges blocker h hedges hsize hdisj
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V,
      H = SimpleGraph.fromEdgeSet (K : Set (Sym2 V)) := ⟨_, rfl⟩
  have hem (e : Sym2 V) (he : e ∈ K) : e ∈ G.edgeSet := hedges e (hKE he)
  have hHE : H.edgeFinset = K := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, hH, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    constructor
    · exact fun he => he.1
    · intro he
      exact ⟨he, G.not_isDiag_of_mem_edgeSet (hem e he)⟩
  have hHG : H ≤ G := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet]
    intro e he
    apply hem e
    rw [← hHE, SimpleGraph.mem_edgeFinset]
    exact he
  refine ⟨S, H, hHG, ?_, ?_, ?_⟩
  · rw [hHE]; exact hKE
  · rw [hHE]; exact hK
  · rw [hHE]; exact hbound

omit [Fintype V] [DecidableEq V] in
/-- A blocker indexed by `Sym2` is independent of which endpoint is written
first. This is not an assumption that a forbidden graph has an edge flip. -/
theorem blocker_orientation_invariant (blocker : Sym2 V → Finset V) (x y : V) :
    blocker s(x, y) = blocker s(y, x) := by
  rw [Sym2.eq_swap]

open scoped Classical in
omit [DecidableEq V] in
/-- If every copy of `F` in the host, whose distinguished edge is retained,
meets that edge's blocker, then the selected-vertex induced graph is `F`-free.
Copies are ordinary (non-induced) injective homomorphisms. Because the
conclusion restricts the vertex set, this statement permits isolated vertices
in `F`. The hypothesis quantifies over all copies and hence all possible
orientations; no edge-flipping automorphism is assumed. -/
theorem selected_induce_free_of_rooted_blockers {U : Type*}
    (F : SimpleGraph U) (G H : SimpleGraph V) (a b : U) (hab : F.Adj a b)
    (S : Finset V) (blocker : Sym2 V → Finset V) (hHG : H ≤ G)
    (havoid : ∀ e ∈ H.edgeFinset, Disjoint (blocker e) S)
    (hhit : ∀ φ : F.Copy G, s(φ a, φ b) ∈ H.edgeFinset →
      ∃ x, φ x ∈ blocker s(φ a, φ b)) :
    F.Free (H.induce (S : Set V)) := by
  classical
  intro hcopy
  obtain ⟨φ⟩ := hcopy
  let ψ : F.Copy G :=
    (SimpleGraph.Copy.ofLE H G hHG).comp ((SimpleGraph.Copy.induce H (S : Set V)).comp φ)
  have he : s(ψ a, ψ b) ∈ H.edgeFinset := by
    apply SimpleGraph.mem_edgeFinset.mpr
    change H.Adj (φ a : V) (φ b : V)
    exact φ.toHom.map_adj hab
  obtain ⟨x, hx⟩ := hhit ψ he
  have hxS : ψ x ∈ S := by
    change (φ x : V) ∈ S
    exact (φ x).property
  exact (Finset.disjoint_left.mp (havoid _ he)) hx hxS

omit [Fintype V] [DecidableEq V] in
/-- A preconnected graph containing the distinguished edge has no isolated
vertices, as in the connected-graph hypothesis of the edge-gluing argument. -/
theorem preconnected_no_isolates_of_adj {U : Type*} (F : SimpleGraph U)
    (a b : U) (hab : F.Adj a b) (hconn : F.Preconnected) :
    ∀ x, ∃ y, F.Adj x y := by
  have : Nontrivial U := ⟨⟨a, b, hab.ne⟩⟩
  intro x
  apply (SimpleGraph.mem_support F).mp
  rw [hconn.support_eq_univ]
  trivial

open scoped Classical in
/-- Spanning version of the rooted-blocker conclusion. The additional
hypothesis that every vertex of `F` has a neighbor is essential: isolated
vertices of a spanning copy need not lie in the selected set. -/
theorem spanning_free_of_rooted_blockers {U : Type*}
    (F : SimpleGraph U) (G H : SimpleGraph V) (a b : U) (hab : F.Adj a b)
    (S : Finset V) (blocker : Sym2 V → Finset V) (hHG : H ≤ G)
    (hnoisolates : ∀ x, ∃ y, F.Adj x y)
    (hsafe : ∀ e ∈ H.edgeFinset,
      e.toFinset ⊆ S ∧ Disjoint (blocker e) S)
    (hhit : ∀ φ : F.Copy G, s(φ a, φ b) ∈ H.edgeFinset →
      ∃ x, φ x ∈ blocker s(φ a, φ b)) :
    F.Free H := by
  classical
  intro hcopy
  obtain ⟨φ⟩ := hcopy
  have hselected (x : U) : φ x ∈ S := by
    obtain ⟨y, hy⟩ := hnoisolates x
    have he : s(φ x, φ y) ∈ H.edgeFinset := by
      apply SimpleGraph.mem_edgeFinset.mpr
      change H.Adj (φ x) (φ y)
      exact φ.toHom.map_adj hy
    apply (hsafe _ he).1
    simp
  let ψ : F.Copy G := (SimpleGraph.Copy.ofLE H G hHG).comp φ
  have he : s(ψ a, ψ b) ∈ H.edgeFinset := by
    apply SimpleGraph.mem_edgeFinset.mpr
    change H.Adj (φ a) (φ b)
    exact φ.toHom.map_adj hab
  obtain ⟨x, hx⟩ := hhit ψ he
  have hxS : ψ x ∈ S := by
    change φ x ∈ S
    exact hselected x
  exact (Finset.disjoint_left.mp (hsafe _ he).2) hx hxS

open scoped Classical in
/-- Extraction and spanning `F`-freeness together. The hitting hypothesis is
stated for all host copies whose distinguished edge is in the original edge
set, so it applies in particular to any retained edge. -/
theorem exists_spanning_blocker_extraction_free {U : Type*}
    (F : SimpleGraph U) (G : SimpleGraph V) (a b : U) (hab : F.Adj a b)
    (edges : Finset (Sym2 V)) (blocker : Sym2 V → Finset V) (h : ℕ)
    (hedges : ∀ e ∈ edges, e ∈ G.edgeSet)
    (hsize : ∀ e ∈ edges, (blocker e).card ≤ h)
    (hdisj : ∀ e ∈ edges, Disjoint e.toFinset (blocker e))
    (hnoisolates : ∀ x, ∃ y, F.Adj x y)
    (hhit : ∀ φ : F.Copy G, s(φ a, φ b) ∈ edges →
      ∃ x, φ x ∈ blocker s(φ a, φ b)) :
    ∃ (S : Finset V) (H : SimpleGraph V),
      H ≤ G ∧ H.edgeFinset ⊆ edges ∧
      (∀ e ∈ H.edgeFinset, e.toFinset ⊆ S ∧ Disjoint (blocker e) S) ∧
      edges.card ≤ 2 ^ (h + 2) * H.edgeFinset.card ∧ F.Free H := by
  classical
  obtain ⟨S, H, hHG, hsub, hsafe, hcount⟩ :=
    exists_spanning_blocker_extraction G edges blocker h hedges hsize hdisj
  refine ⟨S, H, hHG, hsub, hsafe, hcount, ?_⟩
  apply spanning_free_of_rooted_blockers F G H a b hab S blocker hHG hnoisolates hsafe
  intro φ he
  exact hhit φ (hsub he)

open scoped Classical in
/-- Restricting a graph to a set containing both endpoints of every edge
preserves its edge count, despite changing the vertex type. -/
theorem card_edgeFinset_induce_eq_of_endpoints (H : SimpleGraph V) (S : Finset V)
    (hend : ∀ e ∈ H.edgeFinset, e.toFinset ⊆ S) :
    (H.induce (S : Set V)).edgeFinset.card = H.edgeFinset.card := by
  classical
  have hs : H.support ⊆ (S : Set V) := by
    intro v hv
    obtain ⟨w, hw⟩ := (SimpleGraph.mem_support H).mp hv
    have he : s(v, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hw
    exact hend _ he (by simp)
  convert SimpleGraph.card_edgeFinset_induce_of_support_subset (G := H) (s := (S : Set V)) hs using 1
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

open scoped Classical in
/-- If `F` may have isolated vertices, extraction still gives an `F`-free
subgraph on the selected vertex set, with the full retained edge count. -/
theorem exists_blocker_extraction_induce_free {U : Type*}
    (F : SimpleGraph U) (G : SimpleGraph V) (a b : U) (hab : F.Adj a b)
    (edges : Finset (Sym2 V)) (blocker : Sym2 V → Finset V) (h : ℕ)
    (hedges : ∀ e ∈ edges, e ∈ G.edgeSet)
    (hsize : ∀ e ∈ edges, (blocker e).card ≤ h)
    (hdisj : ∀ e ∈ edges, Disjoint e.toFinset (blocker e))
    (hhit : ∀ φ : F.Copy G, s(φ a, φ b) ∈ edges →
      ∃ x, φ x ∈ blocker s(φ a, φ b)) :
    ∃ (S : Finset V) (H : SimpleGraph V),
      H ≤ G ∧ H.edgeFinset ⊆ edges ∧
      (∀ e ∈ H.edgeFinset, e.toFinset ⊆ S ∧ Disjoint (blocker e) S) ∧
      (H.induce (S : Set V)).edgeFinset.card = H.edgeFinset.card ∧
      edges.card ≤ 2 ^ (h + 2) * (H.induce (S : Set V)).edgeFinset.card ∧
      F.Free (H.induce (S : Set V)) := by
  classical
  obtain ⟨S, H, hHG, hsub, hsafe, hcount⟩ :=
    exists_spanning_blocker_extraction G edges blocker h hedges hsize hdisj
  have hsame := card_edgeFinset_induce_eq_of_endpoints H S (fun e he => (hsafe e he).1)
  refine ⟨S, H, hHG, hsub, hsafe, hsame, ?_, ?_⟩
  · rw [hsame]
    exact hcount
  · apply selected_induce_free_of_rooted_blockers F G H a b hab S blocker hHG
      (fun e he => (hsafe e he).2)
    intro φ he
    exact hhit φ (hsub he)

#print axioms assignments_card
#print axioms exists_many_assignments
#print axioms exists_vertex_selection
#print axioms exists_spanning_blocker_extraction
#print axioms blocker_orientation_invariant
#print axioms selected_induce_free_of_rooted_blockers
#print axioms preconnected_no_isolates_of_adj
#print axioms spanning_free_of_rooted_blockers
#print axioms exists_spanning_blocker_extraction_free
#print axioms card_edgeFinset_induce_eq_of_endpoints
#print axioms exists_blocker_extraction_induce_free
end EdgeRootExtraction713
