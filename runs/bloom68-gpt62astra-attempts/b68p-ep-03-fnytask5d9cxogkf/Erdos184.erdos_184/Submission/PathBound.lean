import Submission.Targets
import Submission.PathBoundFill

/-!
# A linear path partition

Initialize two one-vertex paths at every support vertex. `RootedPaths.fill` inserts all edges
without increasing the number of paths. Dropping paths of length zero (in edges) gives the
requested certificate, in fact without paying for any cycles or singles.
-/

namespace EG
universe u

namespace RootedPaths

variable {V : Type*} [DecidableEq V]

/-- Read a multiset of edge-disjoint rooted paths as an exact `Paths` certificate, skipping
its one-vertex lists. -/
theorem certificate (P : Multiset (Route V)) (hd : (edges P).Nodup) :
    ∃ L, Paths (edges P).toFinset 0 L ∧ L.length ≤ P.card := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simpa [edges] using Paths.paid (Pay.empty (V := V)), by simp⟩
  | cons p P ih =>
    rw [edges_cons, Multiset.nodup_add] at hd
    obtain ⟨L,hL,hle⟩ := ih hd.2.1
    by_cases ht : p.tail = []
    · have hp : p.edges = 0 := by simp [Route.edges,ht,links]
      exact ⟨L,by simpa [hp] using hL, by simp only [Multiset.card_cons]; omega⟩
    · have hlen : 2 ≤ (p.head :: p.tail).length := by
        cases he : p.tail with
        | nil => contradiction
        | cons y t => simp
      have hp : p.edges.toFinset = ed (p.head :: p.tail) := rfl
      have hsep : Disjoint (ed (p.head :: p.tail)) (edges P).toFinset := by
        rw [← hp, Finset.disjoint_left]
        exact fun _ he hf => Multiset.disjoint_left.mp hd.2.2
          (Multiset.mem_toFinset.mp he) (Multiset.mem_toFinset.mp hf)
      refine ⟨(p.head :: p.tail) :: L, ?_, by simp only [List.length_cons, Multiset.card_cons]; omega⟩
      rw [edges_cons, Multiset.toFinset_add, hp]
      exact Paths.cons _ p.nodup hlen hsep hL

end RootedPaths

open RootedPaths

/-- Every simple edge set on `S` partitions into at most `2 * S.card` simple paths. -/
theorem paths_two_mul_card {V : Type u} [DecidableEq V] (S : Finset V) (E : Ed V)
    (hs : Simple E) (hon : On E S) :
    ∃ L, Paths E 0 L ∧ L.length ≤ 2 * S.card := by
  let start (x : V) : Route V := ⟨x,[],by simp⟩
  let B := S.val.map start
  have be : edges (B + B) = 0 := by
    simp only [edges, Multiset.add_bind, B, Multiset.bind_map]
    change S.val.bind (fun _ => 0) + S.val.bind (fun _ => 0) = (0 : Multiset (Sym2 V))
    simp
  have bh : heads (B + B) = S.val + S.val := by
    simp only [heads, B, Multiset.map_add, Multiset.map_map]
    change S.val.map id + S.val.map id = _
    simp
  have h2 (v : V) (hv : v ∈ S) : (heads (B + B)).count v = 2 := by
    rw [bh, Multiset.count_add, Multiset.count_eq_one_of_mem S.nodup hv]
  obtain ⟨Q,hQ,hc⟩ := fill S E hs hon E.val (B + B) none (by simp [be])
    (fun v hv => by rw [h2 v hv]; decide)
    (fun v w hm _ => (h2 v (hon v w hm).1).ge)
  obtain ⟨L,hL,hb⟩ := certificate Q (hQ ▸ E.nodup)
  refine ⟨L,by simpa [hQ] using hL,?_⟩
  calc L.length ≤ Q.card := hb
    _ = (B + B).card := hc
    _ = 2 * S.card := by simp [B, two_mul]

/-- The uniform linear bound with cost constant two. -/
theorem pathBound_two : PathBound.{u} 2 := by
  intro V _ _ S E hs hon
  obtain ⟨L,hL,hb⟩ := paths_two_mul_card S E hs hon
  exact ⟨0,L,hL,by simpa using hb⟩

theorem exists_pathBound : ∃ C, PathBound.{u} C := ⟨2,pathBound_two⟩

end EG
