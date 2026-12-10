import Submission.RoughRegular184
import Submission.RoughExceptional184

/-! # A rough ribbon decomposition of all main edges

Partition first by the type of the neighbor of an active vertex. Regular
bands distinguish active neighbors and the two remaining color classes;
exceptional bands distinguish the cluster of the active end. -/
namespace EG184
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}

namespace RoughBuild

private theorem bands_disjoint (F : Fans J B P) : Disjoint (regEdges F) (excEdges F) := by
  apply Finset.disjoint_left.mpr
  intro e hr he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp he
  obtain ⟨x,hx,y,hy,rfl⟩ := (Finset.mem_filter.mp hc).2
  exact (mem_regSide.mp (reg_neighbor hi (Finset.mem_inter.mp hx).1)).2.1 hy

private theorem bands_all (F : Fans J B P) : regEdges F ∪ excEdges F = mainEdges F := by
  classical
  apply Finset.Subset.antisymm
  · apply Finset.union_subset
    · exact Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset ..)
    · exact Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset ..)
  · intro e he
    obtain ⟨x,hx,hxe⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hxe
    by_cases hy : y ∈ B.Z
    · obtain ⟨hc,hxc⟩ := J.core_spec (active_info hx).1
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨J.cell x,hc,mem_band.mpr
        ⟨he,Or.inl ⟨Finset.mem_inter.mpr ⟨hx,hxc⟩,hy⟩⟩⟩
    · have hyU := (J.onE x y (main_sub F he)).2.1
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨regIndex P y,Finset.mem_univ _,mem_band.mpr
        ⟨he,Or.inl ⟨hx,mem_regSide.mpr ⟨hyU,hy,rfl⟩⟩⟩⟩

end RoughBuild

open RoughBuild in
/-- Every supplied system of fans has a rough decomposition. Each input
path costs at most one nonempty ribbon and two single edges. -/
theorem rough_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ {J : Scene V t} {B : Smooth J} {P : Painted J B} (F : Fans J B P), Nonempty (Rough F) := by
  classical
  refine ⟨1, ?_⟩
  intro V _ t ht J B P F
  have cover := (regular_covered F).union (exceptional_covered F ht) (bands_disjoint F)
  rw [bands_all] at cover
  obtain ⟨rs,hgood,hdis,hsub,hn,hs⟩ := cover
  exact ⟨{
    rs := rs
    singles := mainEdges F \ ink rs
    good := hgood
    disj := hdis
    spare := Finset.sdiff_disjoint
    allEdges := Finset.sdiff_union_of_subset hsub
    npath := by omega
    nsing := by omega }⟩

end EG184
