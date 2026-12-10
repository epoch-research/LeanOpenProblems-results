import Submission.EG184.Compress184Fork
import Submission.EG184.Compress184Task

/-! Conflict-free chunks become physical jobs. The one leftover fork allowed
by even chunking costs at most two singletons per occupied palette slot. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Compress184
open CycleJobs184
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H T : Finset V} {g : ℕ}

/-- Degree and vertex budgets may be enlarged without changing the template. -/
theorem Task.Fits.mono {P : Task G} {f : H → Fin g} {k m k' m' : ℕ}
    (h : P.Fits H T f k m) (a : k ≤ k') (b : m ≤ m') : P.Fits H T f k' m' :=
  ⟨h.sub,h.gap,fun c ↦ (h.localSize c).trans a,h.count.trans b⟩

theorem pattern_task (f : H → Fin g) (P : Pure184.Pattern V) {E : Finset (Sym2 V)} {k : ℕ}
    (hf : P.Fits (label H T f) (Hᶜ ∪ T) E k) (sub : E ⊆ (G \ block G H).edgeFinset) :
    ∃ A : Task G, A.E = E ∧ A.Fits H T f k k := by
  classical
  let pin := Finset.univ.image P.T.port
  let A : Task G := {
    E := E, k := P.T.k, gaps := P.gaps
    x := fun i ↦ P.T.port i, y := fun i ↦ P.T.port (i+1)
    xi := P.T.port.injective.comp Subtype.val_injective
    yi := fun _ _ h ↦ Subtype.ext (add_right_cancel (P.T.port.injective h))
    xy := by
      intro i j eq
      obtain ⟨e,he,hit⟩ := hf.charge i.val
      obtain ⟨t,ht,rfl⟩ := (hf.ordinary _).mpr he
      rcases Sym2.mem_iff.mp hit with a|a
      · exact ht (P.T.port.injective a ▸ i.prop)
      · exact ht (add_right_cancel (P.T.port.injective (eq.symm.trans a)) ▸ j.prop)
    pins := pin, pinned := fun i ↦ ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    incident := fun i ↦ ⟨hf.charge _,hf.charge _⟩
    build := fun p hp ha hs ↦ by
      let F : Filling G P.T P.gaps := {
        ordinary := fun i ↦ (mem_edgeFinset.mp (sub ((hf.ordinary _).mp ⟨i,i.prop,rfl⟩)) : (G \ block G H).Adj _ _).1
        route := p, simple := hp, separate := hs, avoid := fun i ↦ (ha i).mono_right (by
          rintro v ⟨z,rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) }
      let J : Job G := ⟨P.T,F.leg,F.privateLegs, .inl (by rw [←length_cyclicWalk];exact hf.three.trans (arity_le_length P.T.two_le _))⟩
      refine ⟨J.piece,J.isPiece,J.edgeSet_piece.trans ?_⟩
      change (⋃ i, (F.leg i).edgeSet) = _;rw [F.iUnion_edgeSet_leg,Filling.used,Set.union_comm]
      congr 1;ext e;constructor
      · rintro ⟨i,hi⟩;exact (hf.ordinary e).mp ⟨i,i.prop,hi⟩
      · intro he;obtain ⟨i,hi,eq⟩ := (hf.ordinary e).mpr he;exact ⟨⟨i,hi⟩,eq⟩ }
  refine ⟨A,rfl,sub,?_,?_,?_⟩
  · intro i; obtain ⟨eq,hx,hy⟩ := hf.gap i i.prop
    have a : P.T.port i.val ∈ H ∧ P.T.port i.val ∉ T := by simpa using hx
    exact ⟨f ⟨_,a.1⟩,by simp [A,label,a],by change label H T f (P.T.port (i.val+1)) = _;rw [←eq];simp [label,a]⟩
  · intro c; exact (Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)).trans (Finset.card_image_le.trans (by simpa using hf.cap))
  · exact P.gaps.card_le_univ.trans (by simpa using hf.cap)

set_option maxHeartbeats 800000 in
theorem batches (f : H → Fin g) (r B : ℕ) (hB : 0 < B) (U : Finset (Fork V))
    (hotSub : hot G H r ⊆ T) (good : ∀ t ∈ U, t.Good H T f)
    (sep : (U : Set (Fork V)).PairwiseDisjoint Fork.edges) (sub : U.biUnion Fork.edges ⊆ (G \ block G H).edgeFinset) :
    ∃ (N : ℕ) (P : Fin N → Task G) (L : Finset (Sym2 V)),
      (∀ i, (P i).Fits H T f (6*B) (6*B)) ∧
      (Pairwise fun i j ↦ Disjoint (P i).E (P j).E) ∧
      (∀ i, (P i).E ⊆ U.biUnion Fork.edges) ∧
      (U.biUnion Fork.edges ⊆ Finset.univ.biUnion (fun i ↦ (P i).E) ∪ L) ∧
      N ≤ (cross G H).edgeFinset.card / B + (g*(2*r+1)+H.card) ∧
      L.card ≤ 2*(g*(2*r+1)+H.card) := by
  classical
  let : DecidableEq U := Classical.decEq _
  let lab := label H T f
  have hx (a : U) := label_virtual.mp (good a a.prop).same.choose_spec.1
  have hy (a : U) := label_virtual.mp (good a a.prop).same.choose_spec.2
  have small : U.card ≤ (cross G H).edgeFinset.card := by
    apply Pure184.card_by_witness _ _ Fork.edges sep
    intro t ht; let a : U := ⟨t,ht⟩
    have e : s(t.x,t.w) ∈ t.edges := by simp [Fork.edges,Fork.tile,Pure184.Tile.edges]
    exact ⟨_,e,incident_cross (sub (Finset.mem_biUnion.mpr ⟨_,ht,e⟩)) (mem_cell_core (hx a).1) (by simp : t.x ∈ s(t.x,t.w))⟩
  obtain ⟨n,col,hn,hkey,hcol⟩ := colors f r U hotSub good sep sub
  obtain ⟨D,L,dis,cov,prop,hL,hD⟩ := Pure184.colored_chunks col hB
  let stock (S : Finset U) := S.biUnion fun a : U ↦ a.val.edges
  have hsub (S : Finset U) : stock S ⊆ U.biUnion Fork.edges := by
    intro e he; obtain ⟨a,_,he⟩ := Finset.mem_biUnion.mp he;exact Finset.mem_biUnion.mpr ⟨_,a.prop,he⟩
  have work (S : D) : ∃ A : Task G, A.E = stock S ∧ A.Fits H T f (6*B) (6*B) := by
    obtain ⟨⟨pos,even,cap⟩,j,hj⟩ := prop S S.prop
    have tgood (a : U) : a.val.tile.Good lab (Hᶜ ∪ T) := by
      obtain ⟨c,x,y⟩ := (good a a.prop).same
      exact ⟨(good a a.prop).ne,by simpa using And.intro (mem_cell_core (hx a).1) (hx a).2,
        by simpa using And.intro (mem_cell_core (hy a).1) (hy a).2,
        Finset.mem_union_left _ (Finset.mem_compl.mpr (good a a.prop).out),x.trans y.symm⟩
    obtain ⟨a,ha⟩ := Finset.card_ne_zero.mp pos
    obtain ⟨pat,fit⟩ := Pure184.pattern_of_chunk S.val (fun t : U ↦ t.val.tile) lab (Hᶜ ∪ T) pos even
      (fun t _ ↦ tgood t) ⟨Sum.inr (lab a.val.x),fun t ht ↦ congrArg Sum.inr (hkey t a ((hj t ht).trans (hj a ha).symm))⟩
      (fun t ht u hu ne ↦ hcol t u ne ((hj t ht).trans (hj u hu).symm))
    obtain ⟨A,hE,hA⟩ := pattern_task f pat fit ((hsub S).trans sub)
    refine ⟨A,hE,hA.mono (by omega) (by omega)⟩
  choose A hE hf using work
  let i := D.equivFin.symm
  refine ⟨D.card,fun z ↦ A (i z),stock L,fun z ↦ hf (i z),?_,fun z ↦ hE (i z) ▸ hsub _,?_,?_,?_⟩
  · intro a b hn;rw [hE,hE];apply Finset.disjoint_left.mpr;intro e he he'
    obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp he;obtain ⟨v,hv,he'⟩ := Finset.mem_biUnion.mp he'
    have ne : (i a).val ≠ (i b).val := fun eq ↦ hn (i.injective (Subtype.ext eq))
    exact Finset.disjoint_left.mp (sep u.prop v.prop (fun eq ↦ Finset.disjoint_left.mp (dis (i a).prop (i b).prop ne) hu ((Subtype.ext eq : u=v) ▸ hv))) he he'
  · intro e he; obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp he;let a : U := ⟨u,hu⟩
    have h := Finset.eq_univ_iff_forall.mp cov a
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨S,hs,ha⟩ := Finset.mem_biUnion.mp h;let z := D.equivFin ⟨S,hs⟩
      have eq : (i z).val = S := by simp [i,z]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hE (i z) ▸ Finset.mem_biUnion.mpr ⟨a,eq ▸ ha,he⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,h,he⟩)
  · exact hD.trans (Nat.add_le_add (Nat.div_le_div_right (by simpa using small)) (by simpa using hn))
  · have bound : (stock L).card ≤ 2*L.card := Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun a _ ↦ a.val.tile.card_edges_le).trans_eq (by simp [mul_comm]))
    exact bound.trans (Nat.mul_le_mul_left _ (hL.trans (by simpa using hn)))

end EG184Work.Compress184
