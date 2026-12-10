import Submission.ClosurePorts

/-! # Closing a whole path batch with one call to a reservoir router -/

namespace EG.Closure
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

private theorem sep_union {I : Finset ℕ} {F G : ℕ → Edges V}
    (hF : (I : Set ℕ).PairwiseDisjoint F) (hG : (I : Set ℕ).PairwiseDisjoint G)
    (cross : ∀ i ∈ I, ∀ j ∈ I, Disjoint (F i) (G j)) :
    (I : Set ℕ).PairwiseDisjoint (fun i => F i ∪ G i) := by
  intro i hi j hj hne
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hF hi hj hne,cross i hi j hj⟩,
    disjoint_union_right.mpr ⟨(cross j hj i hi).symm,hG hi hj hne⟩⟩

/-- Spend just the path-pack budget, covering all of `G` and borrowing only
reserved spokes and `H`-edges internal to `Q`. Other reservoir edges are not claimed. -/
theorem closeBatch {G E H : Edges V} {T Q : Finset V} {c C R : ℕ}
    (hon : On G T) (hTQ : Disjoint T Q) (d : PathPack G T c C)
    (f : Fan E T Q c R) (router : Router H Q R) :
    ∃ D : Edges V, G ⊆ D ∧ D ⊆ G ∪ (f.edges ∪ within H Q) ∧ Parts D ((C * T.card : ℕ) : ℝ) := by
  classical
  obtain ⟨u,v,ports,sepS,load⟩ := f.assignPairs hTQ
    (fun i hi => path_terminals (d.valid i hi).1) d.ends
  -- Orient the return path from the last base endpoint's port back to the first's.
  obtain ⟨r,rPath,sepR⟩ := router d.I v u (fun i hi => ⟨(ports i hi).2.1,(ports i hi).1⟩)
    (fun x hx => (Nat.add_comm ..).trans_le (load x hx))
  let base (i : ℕ) := pedges (d.path i)
  let sp (i : ℕ) : Edges V := {s(d.a i,u i),s(d.b i,v i)}
  let rt (i : ℕ) := pedges (r i)
  let whole (i : ℕ) := (base i ∪ sp i) ∪ rt i
  have gT : G ⊆ within G T := by
    intro e; induction e using Sym2.ind with | _ x y =>
      exact fun he => mem_within.mpr ⟨he,(hon x y he).1,(hon x y he).2.1⟩
  have gSp : Disjoint G f.edges := (f.disjoint_within (H := G) (.inr hTQ.symm)).symm.mono_left gT
  have gRt : Disjoint G (within H Q) := (within_disjoint (E := G) hTQ).mono_left gT
  have spRt : Disjoint f.edges (within H Q) := f.disjoint_within (.inl hTQ)
  have hbase (i) (hi : i ∈ d.I) : base i ⊆ G := (d.valid i hi).1.2.2.2.2
  have hsp (i) (hi : i ∈ d.I) : sp i ⊆ f.edges :=
    insert_subset_iff.mpr ⟨(ports i hi).2.2.1,singleton_subset_iff.mpr (ports i hi).2.2.2⟩
  have hrt (i) (hi : i ∈ d.I) : rt i ⊆ within H Q := path_sub_within (rPath i hi)
  have sepBS : (d.I : Set ℕ).PairwiseDisjoint (fun i => base i ∪ sp i) :=
    sep_union d.sep sepS (fun i hi j hj => gSp.mono (hbase i hi) (hsp j hj))
  have sep : (d.I : Set ℕ).PairwiseDisjoint whole := sep_union sepBS sepR (fun i hi j hj =>
    disjoint_union_left.mpr ⟨gRt.mono (hbase i hi) (hrt j hj),spRt.mono (hsp i hi) (hrt j hj)⟩)
  have hpart : Parts (d.I.biUnion whole) (d.I.card : ℝ) := by
    simpa using Parts.biUnion d.I whole (fun _ => (1:ℝ)) sep (fun i hi =>
      Parts.single (good_close hTQ (d.valid i hi).1 (d.valid i hi).2 (rPath i hi)))
  let rest := G \ d.I.biUnion base
  have hrest : rest ⊆ G := sdiff_subset
  have hd : Disjoint rest (d.I.biUnion whole) := by
    apply (disjoint_biUnion_right ..).mpr; intro i hi
    apply disjoint_union_right.mpr; constructor
    · exact disjoint_union_right.mpr ⟨sdiff_disjoint.mono_right (subset_biUnion_of_mem base hi),
        gSp.mono hrest (hsp i hi)⟩
    · exact gRt.mono hrest (hrt i hi)
  refine ⟨rest ∪ d.I.biUnion whole,?_,?_,(Parts.union hd d.doneParts hpart).mono ?_⟩
  · intro e he
    by_cases hm : e ∈ d.I.biUnion base
    · obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hm
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_union_left _ (mem_union_left _ hb)⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hm⟩)
  · refine union_subset (hrest.trans subset_union_left) (biUnion_subset.mpr fun i hi => ?_)
    exact union_subset (union_subset ((hbase i hi).trans subset_union_left)
      ((hsp i hi).trans (subset_union_left.trans subset_union_right)))
      ((hrt i hi).trans (subset_union_right.trans subset_union_right))
  · exact_mod_cast (Nat.add_comm ..).trans_le d.count

end
end EG.Closure
