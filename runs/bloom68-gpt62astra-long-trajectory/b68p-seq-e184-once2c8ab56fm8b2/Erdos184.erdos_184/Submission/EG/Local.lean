import Submission.EG.Bipartite
import Submission.EG.CutGroups
import Submission.EG.Ports
import Submission.EG.Scale
import Submission.EG.LinkRows
import Submission.EG.NearRows
import Submission.EG.SparseRows

/-! # Isolating vertices in a thick pocket

Split the targets off from a reservoir, classify them by common neighbors,
and set aside ports for the dense class pairs. After pruning, paths in the
near graph and matchings in the far graph give compatible cycle templates.
Close the templates through the reservoir and clean the boundary with the
bipartite partition bound. -/

namespace EG
namespace Local

private theorem units_append (rs ss : List Row) :
    unitEdges (rs ++ ss) = unitEdges rs ∪ unitEdges ss := by
  ext e
  simp only [unitEdges, List.flatten_append, NearRows.mem_parts, Finset.mem_union, List.mem_append]
  aesop

private theorem combine_rows {rs ss : List Row} {T D : Finset ℕ} {f : ℕ → ℕ}
    {E A J : Edges} {m n b d : ℕ} (hA : RowsOK rs T f A m b) (hJ : RowsOK ss D f J n d)
    (hD : D ⊆ T) (hAJ : Disjoint A J) (ha : A ⊆ E) (hj : J ⊆ E) :
    RowsOK (rs ++ ss) T f E (max m n) (b+d) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hA.valid r hr
      exact ⟨h₁,h₂,h₃,h₄.trans (le_max_left ..),h₅⟩
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hJ.valid r hr
      exact ⟨h₁,h₂,h₃,h₄.trans (le_max_right ..),fun p hp => ⟨(h₅ p hp).1, (h₅ p hp).2.trans hD⟩⟩
  · rw [List.flatten_append, List.map_append, List.pairwise_append]
    refine ⟨hA.disj, hJ.disj, ?_⟩
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
    exact hAJ.mono (fun e he => hA.sub (NearRows.mem_parts.mpr ⟨p,hp,he⟩))
      (fun e he => hJ.sub (NearRows.mem_parts.mpr ⟨z,hz,he⟩))
  · rw [units_append]; exact Finset.union_subset (hA.sub.trans ha) (hJ.sub.trans hj)
  · intro v
    simpa only [rowLoad, List.flatten_append, List.flatMap_append, List.count_append] using
      Nat.add_le_add (hA.load v) (hJ.load v)

/-- Once only a stated set of exceptions is missing from the internal
edges, pay those as singles and partition the remaining boundary in one cut. -/
private theorem cleanup {D W : Finset ℕ} {E O S : Edges} {k : ℕ}
    (h : On W E) (ho : O ⊆ E) (hs : S ⊆ E) (hp : Packed O k) (hc : inside D E ⊆ O ∪ S) :
    ∃ F : Edges, F ⊆ E ∧ hits D E ⊆ F ∧ Packed F (k + S.card + 2*W.card) := by
  let B := O ∪ S
  have hB : B ⊆ E := Finset.union_subset ho hs
  have hpS := packed_singles (W := W) (E := S \ O) (fun e he => h e (hs (Finset.sdiff_subset he)))
  have hpB : Packed B (k+S.card) := by
    simpa only [Finset.union_sdiff_self_eq_union] using hp.join
      (hpS.mono (Finset.card_le_card Finset.sdiff_subset)) Finset.disjoint_sdiff
  let C := hits D E \ B
  have hC : C ⊆ E := Finset.sdiff_subset.trans (Finset.filter_subset ..)
  have hcut : Crosses D C := by
    intro e he
    obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hE,hor⟩ := Finset.mem_filter.mp hh
    exact ⟨fun hx hy => hn (hc (Finset.mem_filter.mpr ⟨hE, hx, hy⟩)), fun hy => hor.resolve_right hy⟩
  have hpC := bip_pack (W := W) (fun e he => h e (hC he)) hcut
  refine ⟨B ∪ C, Finset.union_subset hB hC, ?_, hpB.join hpC Finset.disjoint_sdiff⟩
  intro e he
  by_cases hb : e ∈ B
  · exact Finset.mem_union_left C hb
  · exact Finset.mem_union_right B (Finset.mem_sdiff.mpr ⟨he,hb⟩)

private theorem large_pocket {q : ℕ} (hq : 2^10000 ≤ q) {W X : Finset ℕ} {E : Edges}
    (ht₁ : q^10000 ≤ W.card) (ht₂ : W.card ≤ q^10001) (hE : On W E)
    (hx : X ⊆ W) (hn : X.Nonempty) (hcard : W.card ≤ 8 * X.card) (hd : Thick W X E) :
    ∃ (D : Finset ℕ) (F : Edges), D ⊆ X ∧ D.Nonempty ∧ F ⊆ E ∧ hits D E ⊆ F ∧ Packed F (128 * D.card) := by
  classical
  obtain ⟨S,U,f,hsx,huw,hsu,hsc,hf,common⟩ := cut_groups hq ht₁ ht₂ hE hx hd
  have hsw := hsx.trans hx
  obtain ⟨R,hrs,hr,hfar⟩ := choose_ports hq ht₂ hsw hE hf
  let G := coarse (q^10300) f R E
  let K := (inside S E).filter fun e => ¬G.Reachable (f e.1) (f e.2)
  have hK : On S K := by
    intro e he
    obtain ⟨he',hv⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
    exact ⟨hv.1,hv.2,(hE e he').2.2⟩
  obtain ⟨D,hds,hdr,hDc,low⟩ := prune_far hq ht₁ (by omega : W.card ≤ 16 * S.card) hsw hr hK hfar
  let I := inside D E
  let A := I \ K
  let J := I ∩ K
  have hIe : I ⊆ E := Finset.filter_subset ..
  have hJI : J ⊆ I := Finset.inter_subset_left
  have hJK : J ⊆ K := Finset.inter_subset_right
  have hAI : A ⊆ I := Finset.sdiff_subset
  have hT : D ∪ R ⊆ S := Finset.union_subset hds hrs
  have hDW := hds.trans hsw
  have hreach : ∀ e ∈ A, G.Reachable (f e.1) (f e.2) := by
    intro e he
    obtain ⟨heI, hnK⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heE, hxD, hyD⟩ := Finset.mem_filter.mp heI
    by_contra hno
    exact hnK (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE,hds hxD,hds hyD⟩, hno⟩)
  obtain ⟨rs,hrlen,hrcov,near⟩ := near_rows hq ht₂ hE hDW (hrs.trans hsw) hdr hr
    (fun v hv => hf v (hT hv)) hAI hreach
  have hJ : On D J := by
    intro e he
    obtain ⟨heE,hxD,hyD⟩ := Finset.mem_filter.mp (hJI he)
    exact ⟨hxD,hyD,(hE e heE).2.2⟩
  have hdeg (v) (hv : v ∈ D) : (nbr D J v).card ≤ q^6500 := by
    refine (Finset.card_le_card (t := nbr S K v) ?_).trans (low v hv)
    intro u hu
    obtain ⟨huD, he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hds huD, hJK he⟩
  obtain ⟨ss,B,hBJ,far,hscover,hslen⟩ := sparse_rows hq hJ (fun v hv => hf v (hds hv)) hdeg
  have hdis : Disjoint (A ∪ inside R E) J := by
    refine Finset.disjoint_left.mpr fun e he hje => ?_
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_sdiff.mp he).2 (hJK hje)
    · exact Finset.disjoint_left.mp hdr (hJ e hje).1 (Finset.mem_filter.mp he).2.1
  have ok := combine_rows near far Finset.subset_union_left hdis
    (Finset.union_subset (hAI.trans hIe) (Finset.filter_subset _ E)) (hJI.trans hIe)
  obtain ⟨O,ho,hunits,hO⟩ := link_rows ok (hsu.mono_left hT)
    (fun x hx' y hy' => common x (hT hx') y (hT hy')) (link_room hq)
  rw [units_append] at hunits
  have hcov : I ⊆ O ∪ B := by
    intro e he
    by_cases heK : e ∈ K
    · rcases Finset.mem_union.mp (hscover (Finset.mem_inter.mpr ⟨he,heK⟩)) with h | h
      · exact Finset.mem_union_left B (hunits (Finset.mem_union_right _ h))
      · exact Finset.mem_union_right O h
    · exact Finset.mem_union_left B (hunits (Finset.mem_union_left _ (hrcov (Finset.mem_sdiff.mpr ⟨he,heK⟩))))
  obtain ⟨F,hFE,hcovF,hpack⟩ := cleanup hE ho (hBJ.trans (hJI.trans hIe)) hO hcov
  have hpos := Finset.card_pos.mpr (hn.mono hx)
  refine ⟨D,F,hds.trans hsx, Finset.card_pos.mp (by omega),hFE,hcovF,hpack.mono ?_⟩
  rw [List.length_append]
  have hsmall := (small_extra hq).trans ht₁
  omega

end Local

/-- Uniformly pay for all edges at a nonempty set of targets proportional
only to the number retired, even when vertices outside the targets are thin. -/
theorem local_isolation : LocalIsolation := by
  obtain ⟨t₀, ht₀⟩ := large_scale
  refine ⟨max 128 (t₀*t₀), ?_⟩
  intro W X E hE hx hn hcard hd
  by_cases hsmall : W.card ≤ t₀
  · refine ⟨X,E,Finset.Subset.rfl,hn,Finset.Subset.rfl,Finset.filter_subset .., (packed_singles hE).mono ?_⟩
    have he : E ⊆ W ×ˢ W := fun e he => Finset.mem_product.mpr ⟨(hE e he).1,(hE e he).2.1⟩
    calc
      E.card ≤ (W ×ˢ W).card := Finset.card_le_card he
      _ = W.card * W.card := Finset.card_product ..
      _ ≤ t₀*t₀ := Nat.mul_le_mul hsmall hsmall
      _ ≤ max 128 (t₀*t₀) := le_max_right ..
      _ ≤ max 128 (t₀*t₀) * X.card := Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hn)
  · obtain ⟨q,hq,h₁,h₂⟩ := ht₀ W.card (Nat.lt_of_not_ge hsmall)
    obtain ⟨D,F,hs,hne,hF,hc,hp⟩ := Local.large_pocket hq h₁ h₂ hE hx hn hcard hd
    exact ⟨D,F,hs,hne,hF,hc,hp.mono (Nat.mul_le_mul_right _ (le_max_left ..))⟩

end EG
