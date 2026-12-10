import Submission.EG184.Compress184Quot
import Submission.EG184.Compress184Batch
import Submission.EG184.Compress184Pay

/-! # Exterior compression of a dense core

Duplicate physical incidences give private two-path batches; all other
ordinary edges are represented by a simple quotient.  Lift its optimal
partition together with the batches.  Only the spent graph of the links is
removed from the core before invoking the pure finisher.
-/
open SimpleGraph
open scoped Classical
namespace EG184Work
open Compress184

set_option maxHeartbeats 1600000 in
theorem compress184 : PureFinisher → CoreCompressor := by
  classical
  rintro ⟨C,finish⟩
  refine ⟨C+32,100000,fun {V} _ G H X hH hX hx hs deg hm ↦ ?_⟩
  let s := Fintype.card V
  let m := (G.interedges H Hᶜ).card
  let R := block G H
  let E := (G \ R).edgeFinset
  have hsize : s ≤ X*H.card := by
    obtain ⟨v,hv⟩ := hH
    exact (deg v hv).trans (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_right))
  obtain ⟨n⟩ := scale_exists hX hs hsize hm
  change Scale s H.card m X at n
  obtain ⟨S₀,g,f,hS,hg,route⟩ := core_parts G H hH hX n deg
  let S := S₀.map (inc H)
  let T := S ∪ hot G H n.r
  let U := cross G H
  have hcross : U.edgeFinset.card ≤ m := cross_card G H
  obtain ⟨forks,K,good,ds,dk,inventory,inj⟩ := extract E (by rfl) T f
  have subF : forks.biUnion Fork.edges ⊆ E := inventory ▸ Finset.subset_union_left
  have subK : K ⊆ E := inventory ▸ Finset.subset_union_right
  obtain ⟨N,B,L,bfit,bsep,bsub,cover,hn,hl⟩ := batches f n.r n.B n.B_pos forks
    (show hot G H n.r ⊆ T from Finset.subset_union_right) good ds subF
  let Q := quotient f T K
  obtain ⟨Z,qfit,qsep,qedges⟩ := quotient_jobs f T subK inj
  change Fin (cost Q) → Task G at Z
  let J := Fin N ⊕ Fin (cost Q)
  let P : J → Task G := Sum.elim B Z
  have qsub (j) : (Z j).E ⊆ K := qedges ▸ Finset.subset_biUnion_of_mem (fun z ↦ (Z z).E) (Finset.mem_univ j)
  have fit (j : J) : (P j).Fits H T f (10*n.B+16*X) (6*n.B+8*X) := by
    cases j with
    | inl i => exact (bfit i).mono (by omega) (by omega)
    | inr i => exact (qfit i).mono (by omega) (by omega)
  have separate : Pairwise fun i j ↦ Disjoint (P i).E (P j).E := by
    intro i j ne
    cases i with
    | inl i => cases j with
      | inl j => exact bsep (fun e ↦ ne (congrArg Sum.inl e))
      | inr j => exact dk.mono (bsub i) (qsub j)
    | inr i => cases j with
      | inl j => exact dk.symm.mono (qsub i) (bsub j)
      | inr j => exact qsep (fun e ↦ ne (congrArg Sum.inr e))
  have full : E ⊆ Finset.univ.biUnion (fun j ↦ (P j).E) ∪ L := by
    intro e he;rw [←inventory] at he;rcases Finset.mem_union.mp he with h|h
    · rcases Finset.mem_union.mp (cover h) with h|h
      · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨.inl j,Finset.mem_univ _,hj⟩)
      · exact Finset.mem_union_right _ h
    · rw [←qedges] at h;obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨.inr j,Finset.mem_univ _,hj⟩)
  have rt (c) : Tolerant184.Router R (cell f c \ S) n.b n.ℓ := by
    have rtp := router_pad (route c)
    simp only [Finset.map_sdiff] at rtp
    convert rtp using 1
    ext v; simp [cell,S]
  obtain ⟨D,_,hdmax,Y,yp,ys,yall⟩ := spend P n hcross f S rt fit separate
  have paid := pay P L D (fun j ↦ (fit j).sub) full Y yp ys yall
  have dc : (D.induce (H : Set V)).maxDegree ≤ n.b := ((Embedding.induce (G:=D) (H : Set V)).toCopy.maxDegree_mono).trans hdmax
  have fin := finish_core finish G H hH hx hs n.residue deg (D.induce (H : Set V)) dc
  have charge := n.charge
  have mass := Nat.div_le_div_right (c:=n.B) hcross
  change U.edgeFinset.card / n.B ≤ _ at mass
  change N ≤ U.edgeFinset.card/n.B + _ at hn
  have partbill := Nat.mul_le_mul_right (2*n.r+1) hg
  have c1 : U.edgeFinset.card/n.B + g*(2*n.r+1) ≤ 8*H.card := (Nat.add_le_add mass partbill).trans charge
  have c2 : g*(2*n.r+1) ≤ 8*H.card := (Nat.le_add_left _ _).trans c1
  have nb : N ≤ 9*H.card := hn.trans (by omega)
  have lb : L.card ≤ 18*H.card := hl.trans (by omega)
  have cheap : N + L.card ≤ 27*H.card := by omega
  have cardJ : Fintype.card J = N + cost Q := by simp [J]
  rw [cardJ] at paid
  have total : cost G ≤ (C+32)*H.card + cost Q := by rw [Nat.add_mul];omega
  let a := T.card+g
  let W := WType H T g
  have cardW : Fintype.card W = Hᶜ.card+a := by simp only [W,Compress184.WType,a,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  let e := Fintype.equivFinOfCardEq cardW
  refine ⟨a,Q.map e.toEmbedding,?_,?_,?_⟩
  · have hotSmall := hot_le G H n.r_pos hcross
    have ht := (Finset.card_union_le S (hot G H n.r)).trans (Nat.add_le_add_left hotSmall _)
    have cs : S.card * X^2 ≤ 4*s := by simpa [S] using hS
    have order : a ≤ S.card + (2*m/n.r + 4*X) := by dsimp only [a,T];omega
    have bound := Nat.mul_le_mul_right (X^2) order
    rw [Nat.add_mul S.card] at bound
    exact (bound.trans (Nat.add_le_add cs n.iface)).trans (show 4*s+16*s ≤ (C+32)*s by rw [Nat.add_mul];omega)
  · have cap := quotient_edges_le (T:=T) f subK
    have mapc := card_edgeFinset_map e.toEmbedding Q
    have ce := congrArg (fun S : Set V ↦ (G.induce S).edgeSet.ncard) (Finset.coe_compl H)
    simpa only [edgeFinset_card,Set.fintypeCard_eq_ncard,ce,a] using mapc.le.trans cap
  · rw [cost_map];exact total

end EG184Work
