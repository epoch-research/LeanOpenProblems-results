import Submission.EGDenseAssemble

/-!
# From a multiset of vertex lists to a path partition

Multiplicity in the input edge equality matters: after enumerating the paths, it
ensures that two distinct indices cannot use the same unordered edge.
-/

namespace Erdos184.EG

open EGRoute Finset SimpleGraph

universe u
variable {V : Type u} [Fintype V]

open scoped Classical in
/-- At most `10 * |V|` nontrivial simple vertex lists whose edge multisets sum to the
graph's edge finset give the indexed path partition required by `PathBound`. -/
theorem pathBound_of_multiset (H : SimpleGraph V) (P : Multiset (List V))
    (hp : ∀ l ∈ P, l.Nodup ∧ 2 ≤ l.length) (hcard : P.card ≤ 10 * Fintype.card V)
    (hEq : (P.map (fun l ↦ ((l.zip l.tail).map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 V)))).sum =
      H.edgeFinset.val) : PathBound H := by
  classical
  let L := P.toList
  let steps (l : List V) := (l.zip l.tail).map (fun e ↦ s(e.1, e.2))
  have hflat : (L.flatMap steps : Multiset (Sym2 V)) = H.edgeFinset.val := by
    rw [← Multiset.coe_bind, show (L : Multiset (List V)) = P from P.coe_toList]
    exact hEq
  have cover {e : Sym2 V} : e ∈ H.edgeFinset ↔ ∃ i : Fin L.length, e ∈ Schedule.edges (L.get i) := by
    change e ∈ H.edgeFinset.val ↔ _
    rw [← hflat, Multiset.mem_coe, List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, he⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hl
      exact ⟨i, List.mem_toFinset.mpr he⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, L.get_mem i, List.mem_toFinset.mp hi⟩
  have good (i : Fin L.length) := hp (L.get i) (Multiset.mem_toList.mp (L.get_mem i))
  have ne (i : Fin L.length) : L.get i ≠ [] :=
    List.length_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) (good i).2)
  let x (i : Fin L.length) := (L.get i).head (ne i)
  let y (i : Fin L.length) := (L.get i).getLast (ne i)
  let path (i : Fin L.length) : RPath H (x i) (y i) := {
    verts := L.get i
    nodup := (good i).1
    chain := (Schedule.isChain_iff_edges H.adj_symm _).mpr fun _ _ he ↦
      mem_edgeFinset.mp (cover.mpr ⟨i, he⟩)
    head_eq := List.head?_eq_some_head (ne i)
    last_eq := List.getLast?_eq_some_getLast (ne i) }
  refine ⟨L.length, (P.length_toList.trans_le hcard), x, y, path, ?_, ?_⟩
  · have hn : (L.flatMap steps).Nodup := Multiset.coe_nodup.mp (hflat ▸ H.edgeFinset.nodup)
    have hd := (List.nodup_flatMap.mp hn).2
    intro i j hij
    apply List.disjoint_toFinset_iff_disjoint.mpr
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd.rel_get_of_lt h
    · exact (hd.rel_get_of_lt h).symm
  · ext e
    simpa only [mem_biUnion, mem_univ, true_and] using (cover (e := e)).symm

/-- Specialize a supported path decomposition to the full vertex set. The argument `paths`
accepts `Erdos184.Bip.paths_of_edges` from `Submission.BipPaths` directly. -/
theorem pathBound_of_supported_paths (H : SimpleGraph V)
    (paths : ∀ (S : Finset V) (E : Edges V), Loopless E → Supported E S →
      ∃ P : Multiset (List V), (∀ p ∈ P, (p.Nodup ∧ 2 ≤ p.length) ∧ ∀ v ∈ p, v ∈ S) ∧
        (P.map (fun l ↦ ((l.zip l.tail).map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 V)))).sum =
          E.val ∧ P.card ≤ 10 * S.card) : PathBound H := by
  classical
  obtain ⟨P, hp, he, hc⟩ := paths univ H.edgeFinset
    (fun v hv ↦ H.loopless.irrefl v (mem_edgeFinset.mp hv)) (fun _ _ _ _ ↦ mem_univ _)
  exact pathBound_of_multiset H P (fun l hl ↦ (hp l hl).1) (by simpa only [card_univ] using hc) he

end Erdos184.EG
