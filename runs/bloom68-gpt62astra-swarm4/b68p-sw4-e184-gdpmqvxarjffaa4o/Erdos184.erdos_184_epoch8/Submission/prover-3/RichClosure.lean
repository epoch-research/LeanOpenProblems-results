import Submission.RichAdapters
import Submission.Anchors
import Submission.CloseLayer
import Submission.TwoLayerGlue
import Submission.RichOracle
import Submission.RichSetup

/-! Close all data edges between rich-connected parts, except for a small residue inside two pools. -/
namespace EG.Rich
open SimpleGraph Finset RouteBatch
variable {V : Type*} [DecidableEq V]

private theorem reachable_word {S : Finset V} (P : Finpartition S) (R : SimpleGraph (Finset V))
    (D : Finset (Sym2 V)) (hreach : ∀ x y, s(x,y) ∈ D → R.Reachable (P.part x) (P.part y))
    (x : V) (t : List V) (y : V) (hD : ∀ e ∈ links (x :: (t ++ [y])), e ∈ D) :
    R.Reachable (P.part x) (P.part y) := by
  induction t generalizing x with
  | nil => exact hreach x y (hD _ <| by simp [links])
  | cons a t ih =>
    have he : links (x :: ((a :: t) ++ [y])) = s(x,a) :: links (a :: (t ++ [y])) := rfl
    simp only [he, List.mem_cons] at hD
    exact (hreach x a (hD _ (.inl rfl))).trans (ih a (fun e h ↦ hD _ (.inr h)))

theorem routeLayer {S B : Finset V} {P : Finpartition S} {G : SimpleGraph V}
    {E Uedges : Finset (Sym2 V)} {R : SimpleGraph (Finset V)} {L Λ load z0 d0 : ℕ}
    (hG : G.edgeSet ⊆ (E : Set (Sym2 V))) (Q : Ports G P B 4 load)
    (hΛ : 0 < Λ) (hz : S.card * L / Λ ≤ z0) (hd : 2*Λ+load ≤ d0)
    (hO : RouteOracle G P B R (S.card * L) z0 d0 L)
    (hreach : ∀ x y, s(x,y) ∈ Uedges → R.Reachable (P.part x) (P.part y))
    (w : FragsOn (S\B) Uedges) :
    ∃ U ⊆ Q.edges, ∃ W ⊆ inner E B, Part (Uedges.val + U.val + W.val) S.card := by
  classical
  obtain ⟨A⟩ := allocateAnchors Q le_rfl (U := S\B) (fun _ h ↦ h) w
  let J := List.finRange w.frags.length
  have hs (i : Fin w.frags.length) := w.onVertices w.frags[i] (List.getElem_mem i.isLt)
  have hsout (i : Fin w.frags.length) : w.frags[i].src ∈ S \ B := hs i _ <| by simp [Frag.seq]
  have hdout (i : Fin w.frags.length) : w.frags[i].dst ∈ S \ B := hs i _ <| by simp [Frag.seq]
  have hA (i) := (Q.enters _ (hsout i) _ (A.a_mem i)).1
  have hB (i) := (Q.enters _ (hdout i) _ (A.b_mem i)).1
  have hra (i) : P.part (A.a i) = P.part w.frags[i].src :=
    P.part_eq_of_mem (P.part_mem.mpr (mem_sdiff.mp (hsout i)).1) (mem_inter.mp (hA i)).1
  have hrb (i) : P.part (A.b i) = P.part w.frags[i].dst :=
    P.part_eq_of_mem (P.part_mem.mpr (mem_sdiff.mp (hdout i)).1) (mem_inter.mp (hB i)).1
  have hJ : J.length ≤ S.card := (by simpa [J] using w.length_le : J.length ≤ (S\B).card) |>.trans (card_le_card sdiff_subset)
  obtain ⟨M, hm⟩ := routeMany J A.b A.a G (fun _ t ↦ ∀ v ∈ t, v ∈ B)
    hJ hΛ A.count_le_swap hz hd (by
      intro i _ F Z hF hZ hdeg
      apply hO F Z hF hZ hdeg _ (mem_inter.mp (hB i)).2 _ (mem_inter.mp (hA i)).2 (A.ne i).symm
      rw [hrb i, hra i]
      symm
      apply reachable_word P R Uedges hreach (t := w.frags[i].middle)
      intro e he
      have hD : e ∈ w.frags.flatMap (fun p ↦ links p.seq) :=
        List.mem_flatMap.mpr ⟨w.frags[i], List.getElem_mem i.isLt, he⟩
      simpa only [← Finset.mem_val, ← w.edge_eq] using (Multiset.mem_coe.mpr hD))
  obtain ⟨mid,hmids⟩ := hm.exists_mid (List.nodup_finRange _)
  have memM (i : Fin w.frags.length) : (i,mid i) ∈ M := hmids ▸ List.mem_map_of_mem (List.mem_finRange i)
  have hp (i) := (hm.paths (i,mid i) (memM i)).1
  have hb (i) := (hm.paths (i,mid i) (memM i)).2.1
  have hn : (CloseLayer.routeEdges A.a A.b mid).Nodup := by
    simpa only [hmids, List.flatMap_map, J, Function.comp_def, RouteBatch.word, CloseLayer.routeEdges] using hm.links_nodup
  obtain ⟨u,hu,f,hf,_,_,worked⟩ := closeLayer w (fun _ h ↦ h : S \ B ⊆ S \ B)
    (fun i ↦ (mem_inter.mp (hA i)).2) (fun i ↦ (mem_inter.mp (hB i)).2) A.edges_le hp hb
    (CloseLayer.routeEdges_le_of_nodup hG hp hn)
  exact ⟨u,hu,f,hf,worked⟩

/-- The piece count here is absolute: two data layers of `|S|` pieces and eight reserves per vertex. -/
theorem richTwoPools {S B0 B1 : Finset V} {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : Finpartition S) (R : SimpleGraph (Finset V)) (E : Finset (Sym2 V))
    (hE : On S E) (hG : G.edgeSet ⊆ (E : Set (Sym2 V))) (hBB : Disjoint B0 B1)
    (hreach : ∀ x y, s(x,y) ∈ E → R.Reachable (P.part x) (P.part y))
    {L Λ T z0 d0 : ℕ} (hΛ : 0 < Λ) (hT : 0 < T) (hz : S.card * L / Λ ≤ z0) (hd : 2*Λ+T ≤ d0)
    (h0 : ∀ x ∈ S \ B0, 4 + 2*S.card*4/T + T + 2*4 ≤ degreeOn G (P.part x ∩ B0) x)
    (h1 : ∀ x ∈ S \ B1, 4 + 2*S.card*4/T + T + 2*4 ≤ degreeOn G (P.part x ∩ B1) x)
    (o0 : RouteOracle G P B0 R (S.card * L) z0 d0 L) (o1 : RouteOracle G P B1 R (S.card * L) z0 d0 L)
    (frags : ∀ U : Finset V, ∀ D, On U D → Nonempty (FragsOn U D)) :
    ∃ E' ⊆ E, On (B0 ∪ B1) E' ∧ Part (E \ E').val (10*S.card) := by
  classical
  obtain ⟨Q0,Q1,hQ⟩ := choosePorts G P B0 B1 hT h0 h1
  refine glueTwoPools hE hBB (Q0.edges_sub_actual hG) (Q1.edges_sub_actual hG) hQ
    (reserves_disjoint_inner_of_crossing (E := E) hBB Q0.edges_crossing Q1.edges_crossing)
    Q0.edges_card_le Q1.edges_card_le ?_ ?_
  · intro D hDE hD
    exact routeLayer hG Q0 hΛ hz hd o0 (fun x y hxy ↦ hreach x y (hDE hxy)) (frags _ _ hD).some
  · intro D hDE hD
    exact routeLayer hG Q1 hΛ hz hd o1 (fun x y hxy ↦ hreach x y (hDE hxy)) (frags _ _ hD).some

end EG.Rich
