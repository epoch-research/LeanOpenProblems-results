import Submission.TokenPath.Orientation
import Submission.TokenPath.Walk

/-!
# Clean auxiliary cycles emit good batches of original path tokens

A batch is good exactly when its original resource union is the edge set of a
connected, 2-regular subgraph. The main theorem constructs this witness from an
injective auxiliary cycle whose selected path interiors are pairwise disjoint
and avoid every vertex of that cycle. Stored paths may have either orientation.
No global properness, finite token type, online invariant, or final decomposition
is assumed.
-/

namespace TokenPath

variable {V : Type*} {T : Type*} {G : SimpleGraph V} {l n : ℕ}

open scoped Classical in
/-- A good batch represents exactly one original-graph simple cycle. -/
def GoodBatch [DecidableEq V] [Fintype V] (D : PathData G T l) (B : Finset T) : Prop :=
  ∃ H : G.Subgraph,
    (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = (↑(B.biUnion D.resources) : Set (Sym2 V))

/-- Regularity does not depend on the enumeration chosen for each finite neighborhood. -/
theorem regular_of_regular {W : Type*} {K : SimpleGraph W}
    {L₁ L₂ : K.LocallyFinite} {d : ℕ}
    (h : @SimpleGraph.IsRegularOfDegree W K L₁ d) :
    @SimpleGraph.IsRegularOfDegree W K L₂ d := by
  have hL : L₁ = L₂ := Subsingleton.elim _ _
  cases hL
  exact h

open scoped Classical in
/-- Unpack a good batch using the caller's ambient adjacency decision procedure. -/
theorem GoodBatch.exists_cycle [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
    {D : PathData G T l} {B : Finset T} (h : GoodBatch D B) :
    ∃ H : G.Subgraph, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = (↑(B.biUnion D.resources) : Set (Sym2 V)) := by
  obtain ⟨H, hH, he⟩ := h
  exact ⟨H, ⟨hH.1, regular_of_regular hH.2⟩, he⟩

open scoped Classical in
/-- Finite image/union bookkeeping does not depend on injectivity of the token map. -/
theorem resources_image_eq_iUnion [DecidableEq V] [DecidableEq T] (D : PathData G T l) (t : Fin n → T) :
    (↑((Finset.univ.image t).biUnion D.resources) : Set (Sym2 V)) =
      ⋃ i, (D.resources (t i) : Set (Sym2 V)) := by
  ext e
  simp

open scoped Classical in
/-- The number of selected tokens is exactly the number of cyclic auxiliary edges. -/
theorem batch_card_of_cyclic_keys [DecidableEq T] (D : PathData G T l) (hn : 3 ≤ n)
    {q : Fin n → V} (hq : Function.Injective q) (t : Fin n → T)
    (hkey : ∀ i, D.key (t i) = s(q i, q (finRotate n i))) :
    (Finset.univ.image t).card = n := by
  rw [Finset.card_image_of_injective _ (token_injective_of_cyclic_keys D hn hq t hkey)]
  simp

open scoped Classical in
/-- Selecting a token at every position of a nonempty cycle gives a nonempty batch. -/
theorem batch_nonempty [DecidableEq T] (hn : 0 < n) (t : Fin n → T) :
    (Finset.univ.image t).Nonempty := by
  exact ⟨t ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

open scoped Classical in
/-- Pointwise membership in the current store gives batch membership in that store. -/
theorem batch_subset [DecidableEq T] (t : Fin n → T) {S : Finset T} (ht : ∀ i, t i ∈ S) :
    Finset.univ.image t ⊆ S := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact ht i

open scoped Classical in
/-- Construct the genuine original cycle with an exact immutable edge ledger.
Only the selected labels must be disjoint and avoid the selected terminals. -/
theorem exists_cycle_of_clean_cycle [DecidableEq V] [DecidableEq T] [Fintype V]
    [DecidableRel G.Adj] (D : PathData G T l)
    (hn : 3 ≤ n) (hl : 0 < l) {q : Fin n → V} (hq : Function.Injective q)
    (t : Fin n → T)
    (hkey : ∀ i, D.key (t i) = s(q i, q (finRotate n i)))
    (hdisj : Pairwise (fun i j => Disjoint (D.labels (t i)) (D.labels (t j))))
    (havoid : ∀ i j, q j ∉ D.labels (t i)) :
    ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
        H.edgeSet = (↑((Finset.univ.image t).biUnion D.resources) : Set (Sym2 V)) ∧
        H.coe.edgeFinset.card = n * l := by
  classical
  let p : Fin n → Fin (l + 1) → V := fun i => D.orientedPath (t i) (q i)
  have hs : ∀ i, p i 0 = q i := fun i => D.orientedPath_zero (t i) (hkey i)
  have hstart : Function.Injective (fun i => p i 0) := by
    intro i j hij
    exact hq ((hs i).symm.trans (hij.trans (hs j)))
  have hclose : ∀ i, p i (Fin.last l) = p (finRotate n i) 0 := by
    intro i
    exact (D.orientedPath_last (t i) (hkey i)).trans (hs (finRotate n i)).symm
  have hlabels : ∀ i, UniformCycleLift.pathInterior p i ⊆
      (D.labels (t i) : Set V) := by
    intro i
    exact (D.orientedPath_interior (t i) (q i)).subset
  have hlabeldisj : Pairwise (fun i j =>
      Disjoint (D.labels (t i) : Set V) (D.labels (t j) : Set V)) := by
    intro i j hij
    exact Finset.disjoint_coe.mpr (hdisj hij)
  have hlabelavoid : ∀ i j, p j 0 ∉ (D.labels (t i) : Set V) := by
    intro i j
    simpa only [hs j, Finset.mem_coe] using havoid i j
  obtain ⟨H, hH, hedges, hcard⟩ := UniformCycleLift.exists_cycle_of_labels hn hl p
    (fun i => (D.labels (t i) : Set V))
    (fun i => D.orientedPath_injective (t i) (q i)) hstart hclose
    (fun i j => D.orientedPath_adjacent (t i) (q i) j) hlabels hlabeldisj hlabelavoid
  refine ⟨H, ⟨hH.1, regular_of_regular hH.2⟩, ?_, hcard⟩
  have hpEdges : ∀ i, UniformCycleLift.pathEdges p i =
      (D.resources (t i) : Set (Sym2 V)) := by
    intro i
    exact D.orientedPath_edges (t i) (q i)
  rw [hedges]
  simp_rw [hpEdges]
  exact (resources_image_eq_iUnion D t).symm

open scoped Classical in
/-- The clean-cycle callback for an online token store: a genuine good batch,
with exactly one distinct token per auxiliary-cycle position. -/
theorem goodBatch_of_clean_cycle [DecidableEq V] [DecidableEq T] [Fintype V] (D : PathData G T l)
    (hn : 3 ≤ n) (hl : 0 < l) {q : Fin n → V} (hq : Function.Injective q)
    (t : Fin n → T)
    (hkey : ∀ i, D.key (t i) = s(q i, q (finRotate n i)))
    (hdisj : Pairwise (fun i j => Disjoint (D.labels (t i)) (D.labels (t j))))
    (havoid : ∀ i j, q j ∉ D.labels (t i)) :
    GoodBatch D (Finset.univ.image t) ∧ (Finset.univ.image t).card = n := by
  obtain ⟨H, hH, hedges, _⟩ := exists_cycle_of_clean_cycle D hn hl hq t hkey hdisj havoid
  exact ⟨⟨H, hH, hedges⟩, batch_card_of_cyclic_keys D hn hq t hkey⟩

open scoped Classical in
/-- Store-contained form, exposing nonemptiness for the emission operation. -/
theorem exists_goodBatch_subset_of_clean_cycle [DecidableEq V] [DecidableEq T] [Fintype V] (D : PathData G T l)
    (hn : 3 ≤ n) (hl : 0 < l) {q : Fin n → V} (hq : Function.Injective q)
    (t : Fin n → T)
    (hkey : ∀ i, D.key (t i) = s(q i, q (finRotate n i)))
    (hdisj : Pairwise (fun i j => Disjoint (D.labels (t i)) (D.labels (t j))))
    (havoid : ∀ i j, q j ∉ D.labels (t i))
    {S : Finset T} (ht : ∀ i, t i ∈ S) :
    ∃ B : Finset T, B ⊆ S ∧ B.Nonempty ∧ GoodBatch D B ∧ B.card = n := by
  obtain ⟨hgood, hcard⟩ := goodBatch_of_clean_cycle D hn hl hq t hkey hdisj havoid
  exact ⟨Finset.univ.image t, batch_subset t ht, batch_nonempty (by omega) t, hgood, hcard⟩

end TokenPath
