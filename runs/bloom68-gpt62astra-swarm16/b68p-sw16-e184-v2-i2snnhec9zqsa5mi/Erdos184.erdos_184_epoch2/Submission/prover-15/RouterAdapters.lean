import Submission.RouterBatch

/-! # Routing interface lemmas

These allow treating paths produced in a subgraph (such as a reserve graph) as
ordinary paths in the original graph, and express coverage and disjointness in
the forms needed by edge-decomposition composition.
-/

namespace EGConnect
open Finset SimpleGraph
open scoped Classical
set_option linter.unusedSectionVars false
universe u v w
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I] {L : Type w}
variable {G H : SimpleGraph V} {a b : I → V} {p : ∀ i, G.Walk (a i) (b i)}
variable {col : I → L} {S : Finset I} {allowed : I → Set V} {len R : ℕ}

@[simp] lemma inside_mapLe (h : G ≤ H) {a b : V} (w : G.Walk a b) :
    inside (w.mapLe h) = inside w := by simp [inside]

lemma Scheduled.mapLe (s : Scheduled col S allowed len R p) (h : G ≤ H) :
    Scheduled col S allowed len R (fun i ↦ (p i).mapLe h) := by
  constructor
  · intro i hi; exact (s.path i hi).mapLe h
  · intro i hi; simpa [Walk.length_mapLe] using s.length i hi
  · intro i hi; simpa only [inside_mapLe] using s.allow i hi
  · intro i hi j hj hn; simpa only [Walk.edgeSet_mapLe_eq_edgeSet] using s.edgedis i hi j hj hn
  · intro i hi j hj hn he; simpa only [inside_mapLe] using s.intdis i hi j hj hn he
  · intro i hi j he; simpa only [inside_mapLe] using s.avoid i hi j he
  · intro v; simpa only [hits, inside_mapLe] using s.load v

lemma Scheduled.interior_disjoint_support (s : Scheduled col S allowed len R p)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (he : col i = col j) :
    Disjoint (inside (p i)) (p j).support.toFinset := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have ⟨hn, hm⟩ := s.avoid i hi j he v hv
  exact Finset.disjoint_left.mp (s.intdis i hi j hj hne he) hv
    (mem_inside.mpr ⟨List.mem_toFinset.mp hv', hn, hm⟩)

lemma Scheduled.support_disjoint_of_ends (s : Scheduled col S allowed len R p)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (he : col i = col j)
    (hsep : Disjoint ({a i,b i} : Finset V) {a j,b j}) :
    Disjoint (p i).support.toFinset (p j).support.toFinset := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  by_cases hi' : v ∈ inside (p i)
  · exact Finset.disjoint_left.mp (s.interior_disjoint_support hi hj hne he) hi' hv'
  by_cases hj' : v ∈ inside (p j)
  · exact Finset.disjoint_left.mp (s.interior_disjoint_support hj hi hne.symm he.symm) hj' hv
  have fi : v ∈ ({a i,b i} : Finset V) := by_contra fun h ↦ hi' (Finset.mem_sdiff.mpr ⟨hv, h⟩)
  have fj : v ∈ ({a j,b j} : Finset V) := by_contra fun h ↦ hj' (Finset.mem_sdiff.mpr ⟨hv', h⟩)
  exact Finset.disjoint_left.mp hsep fi fj

lemma usedBy_le (S : Finset I) (p : ∀ i, G.Walk (a i) (b i)) : usedBy S p ≤ G :=
  Finset.sup_le (fun i _ ↦ (p i).toSubgraph.spanningCoe_le)

lemma mem_edgeSet_usedBy {S : Finset I} {e : Sym2 V} :
    e ∈ (usedBy S p).edgeSet ↔ ∃ i∈S, e ∈ (p i).edgeSet := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [show usedBy (∅ : Finset I) p = ⊥ from Finset.sup_empty]; simp
  | insert i S hi ih =>
    rw [show usedBy (insert i S) p = (p i).toSubgraph.spanningCoe ⊔ usedBy S p from Finset.sup_insert,
      edgeSet_sup, Set.mem_union, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph, ih]
    simp

lemma usedBy_mapLe (h : G ≤ H) : usedBy S (fun i ↦ (p i).mapLe h) = usedBy S p := by
  apply SimpleGraph.edgeSet_inj.mp
  ext e; simp only [mem_edgeSet_usedBy, Walk.edgeSet_mapLe_eq_edgeSet]

/-- Standard deterministic routing instantiation for a cut-dense block. -/
theorem schedule_dense (B : Finset V) (k R N D M : ℕ) (hk : 0<k) (hdense : CutDense G B k)
    (ha : ∀ i, a i ∈ B) (hb : ∀ i, b i ∈ B)
    (col : I → L) (hR : 0<R) (hN : Fintype.card I*(8*k+1) ≤ R*N)
    (hD : ∀ v, (endsAt a b v).card ≤ D) (hM : ∀ i, (batchOf col i).card ≤ M)
    (hroom : 4*k * ((N+M*(8*k+3))+2*(R+D)) ≤ B.card) :
    ∃ p : ∀ i, G.Walk (a i) (b i), Scheduled col univ (fun _ ↦ ↑B) (8*k) R p ∧
      (∀ v, (usedBy univ p).degree v ≤ 2*(R+D)) := by
  classical
  apply schedule_paths col (fun _ ↦ ↑B) (8*k) R N D M hR hN hD hM
  intro i T X hd hX haX hbX
  have hn := (Nat.mul_le_mul_left (4*k) (Nat.add_le_add_right hX (2*(R+D)))).trans hroom
  obtain ⟨p,hp,hl,hs⟩ := exists_clean_path G T B X k _ hk hdense (fun x _ ↦ hd x) hn
    (Finset.mem_sdiff.mpr ⟨ha i,haX⟩) (Finset.mem_sdiff.mpr ⟨hb i,hbX⟩)
  exact ⟨p,hp,hl,fun z hz ↦ (Finset.mem_sdiff.mp (hs z hz)).2,
    fun z hz ↦ (Finset.mem_sdiff.mp (hs z (mem_inside.mp hz).1)).1⟩

end EGConnect
