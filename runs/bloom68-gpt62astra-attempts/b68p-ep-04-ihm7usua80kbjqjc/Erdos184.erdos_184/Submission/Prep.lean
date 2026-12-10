import Submission.PrepLift
import Submission.PrepSegments

/-! Partition the edges inside `U` into simple paths with bounded endpoint demand. -/

namespace EG
open Function SimpleGraph Finset Relation

namespace Prep.Routing
variable {I V : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {U : Finset V}

/-- Take one maximal segment per start. Its stop port, just like its start
port, is unavailable to any other segment. -/
theorem toPrepared (R : Routing G U I) : Nonempty (Prepared G U 16) := by
  classical
  choose z w hr hz hp hn hs he using R.walk_to_stop
  let p (i : I) : Journey G := ⟨(R.d i).fst, (R.d (z i)).snd, w i⟩
  let S := univ.filter (Start R.step)
  let paths := S.image p
  have start {i} : i ∈ S ↔ Start R.step i := by simp [S]
  have edges (i : I) (e : Sym2 V) : e ∈ (p i).edges ↔
      ∃ k, ReflTransGen R.step i k ∧ (R.d k).edge = e := by
    simpa only [Journey.edges, p, List.mem_toFinset] using he i e
  have same {i j k : I} (hi : i ∈ S) (hj : j ∈ S)
      (hik : ReflTransGen R.step i k) (hjk : ReflTransGen R.step j k) : i = j :=
    (R.rooted k).unique ⟨start.mp hi, hik⟩ ⟨start.mp hj, hjk⟩
  have cover : paths.biUnion Journey.edges = inside G U := by
    rw [← R.cover]; ext e; constructor
    · intro h; obtain ⟨q, hq, heq⟩ := mem_biUnion.mp h
      obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      obtain ⟨k, _, hk⟩ := (edges i e).mp heq
      exact mem_image.mpr ⟨k, mem_univ _, hk⟩
    · intro h; obtain ⟨k, _, rfl⟩ := mem_image.mp h
      obtain ⟨i, hi, hik⟩ := (R.rooted k).exists
      exact mem_biUnion.mpr ⟨p i, mem_image_of_mem _ (start.mpr hi),
        (edges i _).mpr ⟨k, hik, rfl⟩⟩
  have disj : Set.PairwiseDisjoint (paths : Set (Journey G)) Journey.edges := by
    intro q hq q' hq' hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hq; obtain ⟨j, hj, rfl⟩ := mem_image.mp hq'
    apply Finset.disjoint_left.mpr; intro e h1 h2
    obtain ⟨k, hik, hk⟩ := (edges i e).mp h1
    obtain ⟨k', hjk, hk'⟩ := (edges j e).mp h2
    obtain rfl := R.inj (hk.trans hk'.symm)
    exact hne (congrArg p (same hi hj hik hjk))
  let A (v : V) := S.filter fun i => (R.d i).fst = v
  let B (v : V) := S.filter fun i => (R.d (z i)).snd = v
  have cardA (v : V) : (A v).card ≤ 8 := by
    apply le_trans (card_le_card ?_) (R.start_bound v)
    intro i h
    obtain ⟨hi, hv⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _, start.mp hi, hv⟩
  have cardB (v : V) : (B v).card ≤ 8 := by
    apply le_trans (card_le_card_of_injOn z ?_ ?_) (R.stop_bound v)
    · intro i h; exact mem_filter.mpr ⟨mem_univ _, hz _, (mem_filter.mp h).2⟩
    · intro i hi j hj hij
      exact same (mem_filter.mp hi).1 (mem_filter.mp hj).1 (hr i) (hij ▸ hr j)
  have sCover : S ⊆ U.biUnion A := by
    intro i hi
    exact mem_biUnion.mpr ⟨(R.d i).fst, R.inU _ (R.fst_mem i), mem_filter.mpr ⟨hi, rfl⟩⟩
  have count : paths.card ≤ 16 * U.card := calc
    paths.card ≤ S.card := card_image_le
    _ ≤ (U.biUnion A).card := card_le_card sCover
    _ ≤ ∑ v ∈ U, (A v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ U, 16 := sum_le_sum fun v _ => (cardA v).trans (by decide)
    _ = 16 * U.card := by simp [mul_comm]
  refine ⟨{ singles := ∅, paths := paths, isPath := ?_, distinctEnds := ?_, stays := ?_,
            partition := by simpa only [empty_union] using cover, singleDisj := by simp,
            pathDisj := disj, singlesBound := by simp, pathsBound := count, endBound := ?_ }⟩
  · intro q h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact hp i
  · intro q h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact hn i
  · intro q h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact fun v hv => R.inU i (hs i v hv)
  · intro v
    have hsub : (paths.filter fun q => q.src = v ∨ q.dst = v) ⊆ ((A v) ∪ (B v)).image p := by
      intro q h; obtain ⟨hq, hv⟩ := mem_filter.mp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      apply mem_image_of_mem; apply mem_union.mpr
      exact hv.imp (fun h => mem_filter.mpr ⟨hi, h⟩) (fun h => mem_filter.mpr ⟨hi, h⟩)
    exact (card_le_card hsub).trans (card_image_le.trans ((card_union_le _ _).trans
      (by have := cardA v; have := cardB v; omega)))

end Prep.Routing

/-- Prepare all edges of `G` with both endpoints in `U`. No single edges
need to be set aside; even a segment of length one is a path. -/
theorem prepare {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    Nonempty (Prepared G U 16) := by
  classical
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  obtain ⟨R⟩ := Prep.lift_routing G U
  exact R.toPrepared

end EG
