import Submission.E184.Cost
import Submission.GraphAux.StairPaths

/-! # Stair paths on the finite support of an edge set -/

namespace Erdos184.EG

open Function SimpleGraph

/-- Forgetting vertex labels along an embedding commutes with taking consecutive
edges, including when changing from the stair-path API to the cost API. -/
private theorem project_pathEdges {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) (p : List A) :
    pathEdges (p.map f) = (StairPaths.pathEdges p).map f.sym2Map := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p => simpa using congrArg (insert s(f a, f b)) ih

/-- Partition a supported nonloop edge set into nontrivial simple paths. All
vertices of the paths belong to `U`; at most six paths have any given vertex as
an endpoint. The path count is charged to `U`, not to the ambient type. -/
theorem On.exists_stair_paths {V : Type*} [DecidableEq V] {E : ESet V} {U : Finset V}
    (hOn : On E U) :
    ∃ P : Finset (List V), (∀ p ∈ P, 2 ≤ p.length ∧ p.Nodup) ∧
      (∀ p ∈ P, ∀ v ∈ p, v ∈ U) ∧
      (P : Set (List V)).PairwiseDisjoint pathEdges ∧ P.biUnion pathEdges = E ∧
      (∀ v, (P.filter (fun p => p.head? = some v ∨ p.getLast? = some v)).card ≤ 6) ∧
      P.card ≤ 2 * U.card := by
  classical
  let f : U ↪ V := Embedding.subtype _
  let G : SimpleGraph U := fromEdgeSet (f.sym2Map ⁻¹' (E : Set (Sym2 V)))
  have mem (e : Sym2 U) : e ∈ G.edgeFinset ↔ f.sym2Map e ∈ E := by
    induction e using Sym2.ind with | h x y =>
    rw [mem_edgeFinset, mem_edgeSet]
    change (_ ∧ x ≠ y) ↔ _
    exact ⟨And.left, fun he ↦ ⟨he, fun hxy ↦ (hOn _ he).1
      (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val hxy))⟩⟩
  have cover : G.edgeFinset.map f.sym2Map = E := by
    ext e
    constructor
    · intro he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      exact (mem e').mp he'
    · induction e using Sym2.ind with | h x y =>
      intro he
      let x' : U := ⟨x, (hOn _ he).2 x (Sym2.mem_mk_left ..)⟩
      let y' : U := ⟨y, (hOn _ he).2 y (Sym2.mem_mk_right ..)⟩
      exact Finset.mem_map.mpr ⟨s(x',y'), (mem _).mpr he, rfl⟩
  obtain ⟨Q, hpath, hd, hc, hload, hsize⟩ := StairPaths.exists_stair_paths G
  let F : List U ↪ List V := ⟨List.map f, List.map_injective_iff.mpr f.injective⟩
  refine ⟨Q.map F, ?_, ?_, ?_, ?_, ?_, by simpa only [Finset.card_map, Fintype.card_coe] using hsize⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hlen, hn⟩ := hpath q hq
    exact ⟨by simpa [F] using hlen, hn.map f.injective⟩
  · intro p hp v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (show v ∈ q.map f from hv)
    exact u.property
  · intro p hp p' hp' hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp'
    change Disjoint (pathEdges (q.map f)) (pathEdges (r.map f))
    rw [project_pathEdges, project_pathEdges, Finset.disjoint_map]
    exact hd hq hr (fun h ↦ hne (congrArg F h))
  · calc
      (Q.map F).biUnion pathEdges = Q.biUnion (fun p ↦ pathEdges (p.map f)) := by
        rw [Finset.map_eq_image, Finset.image_biUnion]
        rfl
      _ = (Q.biUnion StairPaths.pathEdges).map f.sym2Map := by
        simp only [project_pathEdges, Finset.map_eq_image, Finset.biUnion_image]
      _ = E := by rw [hc, cover]
  · intro v
    rw [Finset.filter_map, Finset.card_map]
    change (Q.filter fun q ↦ (q.map f).head? = some v ∨ (q.map f).getLast? = some v).card ≤ 6
    by_cases hv : v ∈ U
    · let u : U := ⟨v, hv⟩
      have he (o : Option U) : o.map f = some v ↔ o = some u := by
        change f.optionMap o = f.optionMap (some u) ↔ _
        exact f.optionMap.injective.eq_iff
      simpa only [List.head?_map, List.getLast?_map, he] using hload u
    · have he (o : Option U) : o.map f ≠ some v := by
        intro h
        obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact hv u.property
      simp [he]

end Erdos184.EG
