import Submission.BipInterface

/-! Reading vertex words along the orbits of a permutation of the edges. -/
namespace EG184.BI
open Finset

private theorem zipShared {α β γ δ : Type*} (op : β → γ → δ) (a : α → β) (b : α → γ)
    (l : List α) : List.zipWith op (l.map a) (l.map b) = l.map (fun i => op (a i) (b i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

section Orbits
variable {D : Type*} [Fintype D] [DecidableEq D] (p : Equiv.Perm D)

private theorem rotateOrbit (x : D) (k : ℕ) :
    (p.toList x).rotate k = (p.toList x).map (fun e => (p ^ k) e) := by
  rw [← p.toList_pow_apply_eq_rotate]
  apply List.ext_getElem
  · simp [Equiv.Perm.cycleOf_self_apply_pow]
  · intro i hi hi'
    rw [p.getElem_toList, List.getElem_map, p.getElem_toList]
    exact congrArg (fun f : Equiv.Perm D => f x) (Commute.pow_pow_self p i k).eq

private theorem edgesOrbit (src : D → ℕ) (edge : D → Sym2 ℕ)
    (he : ∀ e, s(src e,src (p e)) = edge e) (x : D) :
    cyclicEdges ((p.toList x).map src) = (p.toList x).map edge := by
  rw [cyclicEdges, ← List.map_rotate, rotateOrbit, List.map_map, zipShared]
  simp only [pow_one, Function.comp_apply, he]

private theorem descOrbit (src : D → ℕ) (x : D) :
    desc ((p.toList x).map src) = (p.toList x).countP (fun e => decide (src (p (p e)) < src e)) := by
  rw [desc, ← List.map_rotate, rotateOrbit, List.map_map, zipShared]
  simp [pow_two, Equiv.Perm.mul_apply, List.count_eq_countP, List.countP_map, Function.comp_def]

/-- The flattened edge list reads every element of `D` once. Two-step word descents
count exactly the edges whose second successor has a smaller source. -/
theorem orbitWords (hp : ∀ e, p e ≠ e) (src : D → ℕ) (edge : D → Sym2 ℕ)
    (hinj : Function.Injective edge) (he : ∀ e, s(src e,src (p e)) = edge e) :
    ∃ W : List (List ℕ), (W.flatMap cyclicEdges).Nodup ∧
      (W.flatMap cyclicEdges).toFinset = univ.image edge ∧
      (W.map desc).sum = (univ.filter fun e => src (p (p e)) < src e).card := by
  classical
  let S := Equiv.Perm.SameCycle.setoid p
  let Q := Quotient S
  let _ : Fintype Q := Fintype.ofFinite _
  let orb (q : Q) := p.toList q.out
  have hmem (q : Q) (e : D) : e ∈ orb q ↔ Quotient.mk S e = q := by
    rw [show orb q = p.toList q.out from rfl, Equiv.Perm.mem_toList_iff,
      and_iff_left (Equiv.Perm.mem_support.mpr (hp _))]
    change S.r q.out e ↔ _
    rw [← Quotient.eq, Quotient.out_eq]; exact eq_comm
  let reps : List Q := univ.toList
  have hrep (q : Q) : q ∈ reps := by simp [reps]
  have hnd : (reps.flatMap orb).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun q _ => p.nodup_toList _, ?_⟩
    apply (univ.nodup_toList (α := Q)).imp
    intro q r hne e hq hr
    exact hne (((hmem _ _).mp hq).symm.trans ((hmem _ _).mp hr))
  have hcov (e : D) : e ∈ reps.flatMap orb := List.mem_flatMap.mpr
    ⟨Quotient.mk S e, hrep _, (hmem _ _).mpr rfl⟩
  let W := reps.map (fun q => (orb q).map src)
  have hE : W.flatMap cyclicEdges = (reps.flatMap orb).map edge := by
    simp only [W, List.flatMap_map, List.map_flatMap, orb, edgesOrbit p src edge he]
  refine ⟨W, hE ▸ hnd.map hinj, ?_, ?_⟩
  · rw [hE]; ext; simp [hcov]
  · let bad (e : D) := decide (src (p (p e)) < src e)
    have hcount : (W.map desc).sum = (reps.flatMap orb).countP bad := by
      simp only [W, List.map_map, List.countP_flatMap, Function.comp_def, orb, descOrbit, bad]
    rw [hcount, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext; simp [bad, hcov]

end Orbits
end EG184.BI
