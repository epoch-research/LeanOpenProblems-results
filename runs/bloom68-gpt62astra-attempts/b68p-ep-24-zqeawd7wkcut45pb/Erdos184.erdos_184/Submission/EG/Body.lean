import Submission.EG.BodyPaths
import Submission.EG.BodyCycles

/-! # Covering a body partition and its returns

* `bounded_paths` partitions a raw graph into nontrivial simple words.
* `ReturnPath.atom` closes one such word without global vertex exclusions.
* `cover_paths` pays one atom per index, for exactly the edges used.
* `PathPartition.cover` specializes this to a disjoint ambient edge supply.
-/
namespace EG.Body
open Route

/-- A general constructor with an arbitrary target and real budget. The
witness has exactly one multiset occurrence per index, also for `I = ∅`. -/
theorem cover_of_atoms {ι : Type*} (I : Finset ι) (A : ι → Edges) {E : Edges} {b : ℝ}
    (atom : ∀ i ∈ I, Atom (A i)) (disj : (I : Set ι).PairwiseDisjoint A)
    (total : I.biUnion A = E) (budget : (I.card : ℝ) ≤ b) : Cover E b := by
  refine ⟨I.val.map A, ?_, ?_, by simpa using budget⟩
  · intro P hP
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hP
    exact atom i hi
  · rw [Multiset.bind_map]
    exact (bind_eq_iff I A E).mpr ⟨disj, total⟩

/-- Close an arbitrary finite family, not necessarily supplied by Lovász.
`returns` separates the *whole* returns (arms included). `mixed` need only
exclude shared edges between *different* indices. The body and return
vertex sets, as well as their ambient edge sets, may vary with the index. -/
theorem cover_paths {ι : Type*} (I : Finset ι) {F R : ι → Edges} {S T : ι → VSet}
    {x y a b : ι → ℕ} {p q : ι → List ℕ}
    (hp : ∀ i ∈ I, Path (F i) (S i) (x i) (y i) (p i)) (hxy : ∀ i ∈ I, x i ≠ y i)
    (r : ∀ i ∈ I, ReturnPath (R i) (T i) (x i) (y i) (a i) (b i) (p i) (q i))
    (bodies : (I : Set ι).PairwiseDisjoint (fun i => pathEdges (p i)))
    (returns : (I : Set ι).PairwiseDisjoint (fun i => returnEdges (x i) (y i) (a i) (b i) (q i)))
    (mixed : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (pathEdges (p i)) (returnEdges (x j) (y j) (a j) (b j) (q j))) :
    Cover (I.biUnion (fun i => pathEdges (p i)) ∪
      I.biUnion (fun i => returnEdges (x i) (y i) (a i) (b i) (q i))) (I.card : ℝ) := by
  apply cover_of_atoms I _ (fun i hi => (r i hi).atom (hp i hi) (hxy i hi)) _ Finset.biUnion_union le_rfl
  intro i hi j hj hij
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨bodies hi hj hij, mixed i hi j hj hij⟩,
     Finset.disjoint_union_right.mpr ⟨(mixed j hj i hi hij.symm).symm, returns hi hj hij⟩⟩

/-- Single-core form: if the return supply is edge-disjoint from `E`, only
return/return separation needs to be checked by the caller. Unused edges of
`R` are not charged. For the partition from `bounded_paths` the cost is `m`. -/
theorem PathPartition.cover {ι : Type*} [Fintype ι] {E R : Edges} {S : VSet} {T : ι → VSet}
    {x y a b : ι → ℕ} {p q : ι → List ℕ} (d : PathPartition E S x y p)
    (r : ∀ i, ReturnPath R (T i) (x i) (y i) (a i) (b i) (p i) (q i))
    (supply : Disjoint E R) (separate : ∀ ⦃i j⦄, i ≠ j →
      Disjoint (returnEdges (x i) (y i) (a i) (b i) (q i)) (returnEdges (x j) (y j) (a j) (b j) (q j))) :
    Cover (E ∪ Finset.univ.biUnion (fun i => returnEdges (x i) (y i) (a i) (b i) (q i)))
      (Fintype.card ι : ℝ) := by
  simpa only [d.total, Finset.card_univ] using
    (cover_paths (Finset.univ : Finset ι) (fun i _ => d.valid i) (fun i _ => d.ends_ne i)
      (fun i _ => r i) (fun _ _ _ _ hij => d.edge_disjoint hij) (fun _ _ _ _ hij => separate hij)
      (fun i _ j _ _ => supply.mono (d.valid i).edges (r j).edges_subset))

end EG.Body
