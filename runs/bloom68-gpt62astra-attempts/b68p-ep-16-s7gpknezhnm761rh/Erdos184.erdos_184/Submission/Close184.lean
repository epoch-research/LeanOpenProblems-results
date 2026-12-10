import Submission.CloseCycle184
import Submission.FansChoice184
import Submission.GlobalPacking184

/-! # Final local packing

Close each ready ribbon with its own return path. Keep all the resulting
cycles, then add the designated single edges and the still-unused reserve.
Only properties of the given patch data are needed, at any scale. -/
namespace EG184
set_option linter.style.openClassical false
open scoped Classical
open Finset
universe u

namespace Closing
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}
  {D : Ready F}

private theorem main_sub : mainEdges F ⊆ J.E :=
  (filter_subset ..).trans sdiff_subset

/-- Index by occurrences, so that the list pairwise hypotheses apply without
identifying paths by their vertex or edge sets. -/
private theorem cycle_family (R : Returns D) :
    ∃ C : List (Finset (Sym2 V)), Packing C J.E ∧ used (D.rs.map Ribbon.edges) ⊆ used C ∧
      Disjoint (used C) D.singles ∧ C.length = D.rs.length := by
  let block (i : Fin D.rs.length) := (D.rs.get i).edges ∪ edgeListSet (R.path i)
  have good (i : Fin D.rs.length) := D.good _ (D.rs.get_mem i)
  have skip (i j : Fin D.rs.length) : Disjoint (edgeListSet (R.path i)) (D.rs.get j).edges :=
    (R.skip i).mono_right (good j).sub
  refine ⟨List.ofFn block, ⟨?_, ?_, ?_⟩, ?_, ?_, List.length_ofFn⟩
  · intro W hW
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
    exact union_subset ((good i).sub.trans main_sub) (R.sub i)
  · intro W hW
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
    exact Or.inr (ribbon_cycle (good i) (R.src i) (R.dst i) (R.simple i) (R.inter i))
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    have main := List.pairwise_iff_get.mp (List.pairwise_map.mp D.disj) i j hij
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨main, (skip j i).symm⟩,
      disjoint_union_right.mpr ⟨skip i j, R.disj hij.ne⟩⟩
  · intro e he
    obtain ⟨W, hW, he⟩ := Global.mem_used.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hW
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact Global.mem_used.mpr ⟨block i, List.mem_ofFn.mpr ⟨i,rfl⟩, mem_union_left _ he⟩
  · apply disjoint_left.mpr
    intro e he hs
    obtain ⟨W, hW, he⟩ := Global.mem_used.mp he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
    rcases mem_union.mp he with hm | hr
    · exact disjoint_left.mp D.spare hs (Global.mem_used.mpr
        ⟨_, List.mem_map.mpr ⟨_, D.rs.get_mem i, rfl⟩, hm⟩)
    · exact disjoint_left.mp (R.skip i) hr (D.sub hs)

/-- Append exactly one singleton per edge of a disjoint stock `S`. -/
private theorem add_singles {C : List (Finset (Sym2 V))} {E S : Finset (Sym2 V)}
    (p : Packing C E) (sub : S ⊆ E) (hd : Disjoint (used C) S) :
    ∃ Q, Packing Q E ∧ used Q = used C ∪ S ∧ Q.length = C.length + S.card := by
  have p' : Packing C (used C ∪ S) :=
    ⟨fun W hW _ he => mem_union_left _ (Global.mem_used.mpr ⟨W,hW,he⟩), p.piece, p.disj⟩
  have rest : (used C ∪ S) \ used C = S := union_sdiff_cancel_left hd
  obtain ⟨L, hl, hu, hlen⟩ := Global.singletons S
  obtain ⟨hp, hcov⟩ := Global.finish_append p' (Q := L) (by rwa [rest]) (hu.trans rest.symm)
  exact ⟨C ++ L, Global.pack_sub hp (union_subset (Global.used_sub p) sub), hcov, by simp [hlen]⟩

end Closing

/-- Given returns for a ready patch, pack all edges incident to its kept vertices. -/
theorem close_patch {V : Type u} [Fintype V] {t : ℕ} {J : Scene V t} {B : Smooth J}
    {P : Painted J B} {F : Fans J B P} {D : Ready F} (R : Returns D) :
    ∃ (Q : List (Finset (Sym2 V))) (A : Finset V), Packing Q J.E ∧ A ⊆ J.S ∧
      J.U.card ≤ 10^22 * A.card ∧ Q.length ≤ 10^22 * J.U.card ∧
      ∀ x ∈ A, ∀ y, s(x,y) ∈ J.E → s(x,y) ∈ used Q := by
  obtain ⟨C, pc, covers, spare, lc⟩ := Closing.cycle_family R
  obtain ⟨M, pm, um, lm⟩ := Closing.add_singles pc (D.sub.trans Closing.main_sub) spare
  obtain ⟨Q, pq, uq, lq⟩ := Closing.add_singles pm
    (S := reserve F \ used M) (sdiff_subset.trans F.reserve_subset) disjoint_sdiff
  refine ⟨Q, D.keep, pq, D.safe.trans inter_subset_left, D.rich.trans (Nat.mul_le_mul_right _ (by decide)), ?_, ?_⟩
  · rw [lq, lm, lc]
    calc
      _ ≤ 100 * J.U.card + 1000 * J.U.card + 2 * cap184 * J.U.card :=
        Nat.add_le_add (Nat.add_le_add D.npath D.nsing) ((card_le_card sdiff_subset).trans F.reserve_card_le)
      _ = (100 + 1000 + 2 * cap184) * J.U.card := by simp only [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · intro x hx y he
    rw [uq, union_sdiff_self_eq_union, um]
    by_cases hr : s(x,y) ∈ reserve F
    · exact mem_union_right _ hr
    · have hm : s(x,y) ∈ mainEdges F := mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨he,hr⟩, x, (mem_inter.mp (D.safe hx)).2, Sym2.mem_mk_left ..⟩
      rcases mem_union.mp (D.cov x hx y hm) with hs | hw
      · exact mem_union_left _ (mem_union_right _ hs)
      · exact mem_union_left _ (mem_union_left _ (covers hw))

end EG184
