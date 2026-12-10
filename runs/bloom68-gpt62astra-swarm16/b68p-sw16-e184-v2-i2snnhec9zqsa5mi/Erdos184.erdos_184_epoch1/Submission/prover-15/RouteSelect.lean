import Submission.RouteAPI

/-! # Simultaneous paths from a bounded-deletion reachability oracle -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos184.Routes
variable {V R T : Type*} {G : SimpleGraph V}

/-- A path from `u` to `v` closing a demand supported in `A`. No edge of
this path lies entirely in `A`, so it does not collide with any such demand. -/
structure Valid (A : Finset V) (len : ℕ) {u v : V} (p : G.Walk u v) : Prop where
  isPath : p.IsPath
  length_le : p.length ≤ len
  inside : ∀ x ∈ p.support, x ∈ A → x = u ∨ x = v
  cross : ∀ x y, s(x,y) ∈ p.edgeSet → x ∉ A ∨ y ∉ A

private lemma all_support {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    {P : V → Prop} (h : ∀ x y, H.Adj x y → P y) (ha : P a) : ∀ x ∈ p.support, P x := by
  induction p with
  | nil => simpa using ha
  | cons hy p ih => simpa [ha] using ih (h _ _ hy)

private lemma from_reach {A B : Finset V} {u v : V} {F : SimpleGraph V} {len : ℕ}
    (hu : u ∉ B) (hr : ReachIn (routeGraph G A F B u v) len u v) :
    ∃ p : G.Walk u v, Valid A len p ∧ Disjoint p.edgeSet F.edgeSet ∧
        ∀ x ∈ p.support, x ∉ B := by
  classical
  obtain ⟨q,hq⟩ := hr
  let p := q.bypass
  have hs : ∀ x ∈ p.support, x ∉ B ∧ (x ∉ A ∨ x = u ∨ x = v) :=
    all_support p (fun x y h => ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩) ⟨hu, by simp⟩
  have hedge {x y} (h : s(x,y) ∈ p.edgeSet) : (routeGraph G A F B u v).Adj x y := p.edges_subset_edgeSet h
  refine ⟨p.mapLe routeGraph_le, ⟨q.bypass_isPath.mapLe _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [Walk.length_mapLe] using q.length_bypass_le_length.trans hq
  · simp only [Walk.support_mapLe_eq_support]; intro x hx hxA
    exact (hs _ hx).2.resolve_left (not_not_intro hxA)
  · simp only [Walk.edgeSet_mapLe_eq_edgeSet]; exact fun _ _ h => (hedge h).2.2.1
  · rw [Walk.edgeSet_mapLe_eq_edgeSet, Set.disjoint_left]
    exact fun e => e.ind (fun x y h => (hedge h).2.1)
  · simp only [Walk.support_mapLe_eq_support]; exact fun x hx => (hs x hx).1

/-- The union of the edge sets of the paths already chosen. -/
private def used {u v : R → V} (p : ∀ i, G.Walk (u i) (v i)) (J : Finset R) : SimpleGraph V where
  Adj x y := ∃ i ∈ J, s(x,y) ∈ (p i).edgeSet
  symm := ⟨by intro x y; rw [Sym2.eq_swap (a:=x) (b:=y)]; exact id⟩
  loopless := ⟨by rintro x ⟨i,_,hi⟩; exact G.loopless.irrefl _ ((p i).edges_subset_edgeSet hi)⟩

private lemma mem_used {u v : R → V} (p : ∀ i, G.Walk (u i) (v i))
    (J : Finset R) (e : Sym2 V) : e ∈ (used p J).edgeSet ↔ ∃ i ∈ J, e ∈ (p i).edgeSet :=
  e.ind (fun _ _ => Iff.rfl)

private lemma used_card_le [Fintype V] {u v : R → V} {p : ∀ i, G.Walk (u i) (v i)}
    {J : Finset R} {L : ℕ} (hl : ∀ i ∈ J, (p i).length ≤ L) :
    (used p J).edgeFinset.card ≤ J.card*L := by
  classical
  have hsub : (used p J).edgeFinset ⊆ J.biUnion (fun i => (p i).edges.toFinset) := by
    intro e he
    obtain ⟨i,hi,he⟩ := (mem_used p J e).mp (mem_edgeFinset.mp he)
    exact mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr he⟩
  exact (card_le_card hsub).trans <| card_biUnion_le_card_mul _ _ _ fun i hi =>
    ((p i).edges.toFinset_card_le).trans (by simpa using hl i hi)

private lemma start_adj {u v y : V} {p : G.Walk u v} (hp : p.IsPath) (hy : s(u,y) ∈ p.edgeSet) : p.snd = y :=
  hp.snd_of_toSubgraph_adj ((p.adj_toSubgraph_iff_mem_edges).mpr hy)

private lemma used_degree [Fintype V] {u v : R → V} {p : ∀ i, G.Walk (u i) (v i)}
    {A : Finset V} {len : ℕ} {J : Finset R} (h : ∀ i ∈ J, Valid A len (p i))
    {x : V} (hx : x ∈ A) : (used p J).degree x ≤ (J.filter (fun i => u i = x ∨ v i = x)).card := by
  classical
  let f (i : R) := if u i = x then (p i).snd else (p i).reverse.snd
  change ((used p J).neighborFinset x).card ≤ _
  refine le_trans (card_le_card (t := (J.filter (fun i => u i = x ∨ v i = x)).image f) ?_) card_image_le
  intro y hy
  obtain ⟨i,hi,hxy⟩ := ((used p J).mem_neighborFinset x y).mp hy
  have hs := (h i hi).inside x ((p i).mem_verts_toSubgraph.mp
      (((p i).adj_toSubgraph_iff_mem_edges.mpr hxy).fst_mem)) hx
  have hem : i ∈ J.filter (fun i => u i = x ∨ v i = x) := by simpa [hi, eq_comm (a:=x)] using hs
  apply mem_image.mpr; refine ⟨i, hem, ?_⟩
  by_cases hux : u i = x
  · simp only [f, if_pos hux]
    exact start_adj (h i hi).isPath (hux ▸ hxy)
  · simp only [f, if_neg hux]
    have hvx := hs.resolve_left (Ne.symm hux)
    apply start_adj (h i hi).isPath.reverse
    simpa [← hvx] using hxy

private lemma high_card_le [Fintype V] (F : SimpleGraph V) {d U M : ℕ} (hd : 0 < d)
    (hf : F.edgeFinset.card ≤ M) (hM : 2*M ≤ d*U) :
    (univ.filter (fun x => d < F.degree x)).card ≤ U := by
  classical
  let s := univ.filter (fun x => d < F.degree x)
  change s.card ≤ U
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    s.card * d ≤ ∑ x ∈ s, F.degree x := by
      simpa [Nat.nsmul_eq_mul] using (card_nsmul_le_sum s (fun x => F.degree x) d (fun _ h => (mem_filter.mp h).2.le))
    _ ≤ ∑ x, F.degree x := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2 * F.edgeFinset.card := F.sum_degrees_eq_twice_card_edges
    _ ≤ 2*M := by gcongr
    _ ≤ U*d := Nat.mul_comm d U ▸ hM

/-- Apply the short-connectivity oracle `oracle` successively, packing paths
for all requests. Distinct requests in the same group get vertex-disjoint
paths; unrelated ones may meet, but never share an edge. -/
theorem select [Fintype V] [Fintype R] {A : Finset V} {rel : V → V → Prop}
    {len M b d U g : ℕ} (oracle : RouteOracle G A rel len M b d)
    (src dst : R → V) (grp : R → T)
    (hsrc : ∀ i, src i ∈ A) (hdst : ∀ i, dst i ∈ A) (hrel : ∀ i, rel (src i) (dst i))
    (hpair : ∀ i j, i ≠ j → grp i = grp j → Disjoint ({src i, dst i} : Finset V) {src j, dst j})
    (hg : ∀ t, (univ.filter fun i => grp i = t).card ≤ g)
    (hocc : ∀ x, (univ.filter fun i => src i = x ∨ dst i = x).card ≤ d)
    (hd : 0 < d) (hM : Fintype.card R * len ≤ M) (hU : 2*M ≤ d*U)
    (hb : U + g*(len+1) ≤ b) :
    ∃ p : ∀ i, G.Walk (src i) (dst i),
      (∀ i, Valid A len (p i)) ∧ Pairwise (fun i j => Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (∀ i j, i ≠ j → grp i = grp j → Disjoint (p i).support.toFinset (p j).support.toFinset) := by
  classical
  have hinit i : Nonempty (G.Walk (src i) (dst i)) := by
    obtain ⟨q,_⟩ := oracle ⊥ ∅ _ _ (hsrc i) (hdst i) (by simp) (by simp) (hrel i) (by
      convert Nat.zero_le M using 1
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      simpa only [edgeFinset, Set.mem_toFinset, edgeSet_bot, Set.mem_empty_iff_false] using he) (by simp) (by simp)
    exact ⟨q.mapLe routeGraph_le⟩
  let OK (J : Finset R) (p : ∀ i, G.Walk (src i) (dst i)) : Prop :=
    (∀ i ∈ J, Valid A len (p i)) ∧
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (p i).edgeSet (p j).edgeSet) ∧
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → grp i = grp j → Disjoint (p i).support.toFinset (p j).support.toFinset)
  suffices h : ∀ (J : Finset R), ∃ p, OK J p by
    obtain ⟨p,h₁,h₂,h₃⟩ := h univ
    exact ⟨p, fun i => h₁ i (mem_univ i), fun i j => h₂ i (mem_univ i) j (mem_univ j), fun i j => h₃ i (mem_univ i) j (mem_univ j)⟩
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨fun i => (hinit i).some, by simp [OK]⟩
  | insert r J hr ih =>
    obtain ⟨p, hp, he, hv⟩ := ih
    let F := used p J
    let heavy := univ.filter fun x => d < F.degree x
    let same := (J.filter (fun i => grp i = grp r)).biUnion (fun i => (p i).support.toFinset)
    let bad := heavy ∪ same
    have hF : F.edgeFinset.card ≤ M :=
      (used_card_le (fun i (hi : i ∈ J) => (hp i hi).length_le)).trans ((Nat.mul_le_mul_right len (card_le_univ J)).trans hM)
    have hbF : bad.card ≤ b := (card_union_le _ _).trans <| le_trans (Nat.add_le_add (high_card_le F hd hF hU) ?_) hb
    case refine_1 =>
      refine (card_biUnion_le_card_mul _ _ (len+1) (fun i hi => ?_)).trans ?_
      · exact ((p i).support.toFinset_card_le).trans (by simpa using Nat.add_le_add_right ((hp i (mem_filter.mp hi).1).length_le) 1)
      · exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset_filter _ (subset_univ J))).trans (hg _))
    have hsmall (x : V) (hx : x ∈ A) : F.degree x ≤ d :=
      (used_degree hp hx).trans ((card_le_card (filter_subset_filter _ (subset_univ J))).trans (hocc x))
    have hnotbad (x : V) (hx : x ∈ ({src r, dst r} : Finset V)) (hxA : x ∈ A) : x ∉ bad := by
      intro hxB
      rcases mem_union.mp hxB with hh | hs
      · exact (not_lt_of_ge (hsmall x hxA)) (mem_filter.mp hh).2
      · obtain ⟨i, hi, hs⟩ := mem_biUnion.mp hs
        obtain ⟨hij, higr⟩ := mem_filter.mp hi
        have hiends := (hp i hij).inside x (List.mem_toFinset.mp hs) hxA
        exact (Finset.disjoint_left.mp (hpair r i ((ne_of_mem_of_not_mem hij hr).symm) higr.symm) hx)
          (by simpa using hiends)
    have hdeg (x : V) (hx : x ∉ bad) : F.degree x ≤ d := le_of_not_gt fun hh => hx <|
      mem_union_left _ (show x ∈ heavy from mem_filter.mpr ⟨mem_univ _,hh⟩)
    have hsrcB := hnotbad _ (mem_insert_self _ _) (hsrc r)
    have hdstB := hnotbad _ (by simp : dst r ∈ ({src r,dst r} : Finset V)) (hdst r)
    obtain ⟨q, hq, hqe, hqavoid⟩ := from_reach hsrcB <|
      oracle F bad _ _ (hsrc r) (hdst r) hsrcB hdstB (hrel r) hF hbF hdeg
    have hedge (i) (hi : i ∈ J) : Disjoint q.edgeSet (p i).edgeSet := hqe.mono_right fun e he =>
      (mem_used p J e).mpr ⟨i,hi,he⟩
    have hvert (i) (hi : i ∈ J) (hgrp : grp r = grp i) : Disjoint q.support.toFinset (p i).support.toFinset :=
      Finset.disjoint_left.mpr fun _ hxq hxi => hqavoid _ (List.mem_toFinset.mp hxq) <| mem_union_right _
        (show _ ∈ same from mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hgrp.symm⟩,hxi⟩)
    let P := Function.update p r q
    have hP : P r = q := Function.update_self _ _ _
    have hP' {i} (hi : i ∈ J) : P i = p i := Function.update_of_ne (ne_of_mem_of_not_mem hi hr) _ _
    refine ⟨P, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with h|h
      · subst i; simpa only [hP] using hq
      · simpa only [hP' h] using hp i h
    · intro i hi j hj hne
      rcases mem_insert.mp hi with hir|hi' <;> rcases mem_insert.mp hj with hjr|hj'
      · exact False.elim (hne (hir.trans hjr.symm))
      · subst i; simpa only [hP, hP' hj'] using hedge j hj'
      · subst j; simpa only [hP, hP' hi'] using (hedge i hi').symm
      · simpa only [hP' hi', hP' hj'] using he i hi' j hj' hne
    · intro i hi j hj hne hgr
      rcases mem_insert.mp hi with hir|hi' <;> rcases mem_insert.mp hj with hjr|hj'
      · exact False.elim (hne (hir.trans hjr.symm))
      · subst i; simpa only [hP, hP' hj'] using hvert j hj' hgr
      · subst j; simpa only [hP, hP' hi'] using (hvert i hi' hgr.symm).symm
      · simpa only [hP' hi', hP' hj'] using hv i hi' j hj' hne hgr

end Erdos184.Routes