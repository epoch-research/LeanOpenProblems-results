import Submission.Router184

/-! An occurrence-indexed interface to the list-valued router. Enumerating a
finite type remembers distinct occurrences of identical requests. -/
namespace EG184.Returning
noncomputable section
open Finset Router
set_option linter.style.openClassical false
open scoped Classical
universe u v
variable {V : Type u}

def atPort (x y : V) : ℕ := if x = y then 1 else 0

private theorem load_ofFn {n : ℕ} (q : Fin n → Request V) (v : V) :
    endpointLoad (List.ofFn q) v = ∑ i, (atPort (q i).src v + atPort (q i).dst v) := by
  induction n with
  | zero => simp [endpointLoad]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,endpointLoad,ih]
    simp only [atPort,eq_comm]; omega

private theorem disj_get {p : List (List V)} (h : (p.map edgeListSet).Pairwise Disjoint)
    (i j : Fin p.length) (hne : i ≠ j) : Disjoint (edgeListSet (p.get i)) (edgeListSet (p.get j)) := by
  have aux (a b : Fin p.length) (h' : a < b) := List.pairwise_iff_getElem.mp h a b
    (by simp) (by simp) h'
  rcases lt_or_gt_of_ne hne with hl | hl
  · simpa only [List.getElem_map,List.get_eq_getElem] using aux i j hl
  · simpa only [List.getElem_map,List.get_eq_getElem] using (aux j i hl).symm

/-- Run one cluster, sharing the unused edges among all palettes. -/
theorem route_indexed {I : Type v} [Fintype I] {E : Finset (Sym2 V)} {C pass Z : Finset V} {t : ℕ}
    (L : Layers E C t) (ht : 8 ≤ t) (hz : Z.card ≤ t^450) (q : I → Request V)
    (ok : ∀ i, Admissible L pass (q i)) (size : Fintype.card I ≤ t^1010)
    (load : ∀ v ∈ C, (∑ i, (atPort (q i).src v + atPort (q i).dst v)) ≤ t^970) :
    ∃ p : I → List V, (∀ i, Routed E C pass Z t (q i) (p i)) ∧
      Pairwise fun i j => Disjoint (edgeListSet (p i)) (edgeListSet (p j)) := by
  let e := Fintype.equivFin I
  let Q := List.ofFn fun i => q (e.symm i)
  have len : Q.length = Fintype.card I := List.length_ofFn
  have adm : ∀ r ∈ Q, Admissible L pass r := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ok _
  have loads (v : V) (hv : v ∈ C) : endpointLoad Q v ≤ t^970 := by
    rw [load_ofFn]
    exact ((e.symm.sum_comp (fun i => atPort (q i).src v + atPort (q i).dst v)).le.trans (load v hv))
  obtain ⟨p,sol⟩ := route_requests L ht hz Q adm (len.le.trans size) loads
  let idx (i : I) : Fin p.length := (e i).cast (len.symm.trans sol.matched.length_eq)
  refine ⟨fun i => p.get (idx i), ?_, ?_⟩
  · intro i
    have h := sol.matched.get (i := (e i).val) (len.symm ▸ (e i).isLt) (idx i).isLt
    simpa [Q, List.get_ofFn, idx, Fin.ext_iff] using h
  · intro i j hne
    apply disj_get sol.disj
    exact fun h => hne (e.injective (Fin.ext (congrArg (fun x : Fin p.length => x.val) h)))

end
end EG184.Returning
