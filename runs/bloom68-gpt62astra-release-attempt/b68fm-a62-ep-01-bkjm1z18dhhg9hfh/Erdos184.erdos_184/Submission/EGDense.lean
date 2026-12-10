import Submission.EGSpot
import Submission.EGRouteOne
import Submission.EGJoin
import Submission.EGInner
import Submission.EGOutside

/-!
# Assembling a dense patch

The supported part of the boundary is paid as a single bipartite graph. In
its complement, pack the interior and exterior separately and join their
combined list of batches using the untouched reservoir. The children are
those given by the exterior packing; its weight estimate pays for the spot.
-/
namespace EG

open Finset

private theorem cross_iff (E : Edges) (W H : Finset ℕ) (x y : ℕ) :
    s(x,y) ∈ crossing E W H ↔ s(x,y) ∈ E ∧ (x ∈ W ∧ y ∈ H ∨ y ∈ W ∧ x ∈ H) := by
  classical
  rw [crossing, mem_filter]
  constructor
  · rintro ⟨he,a,ha,b,hb,hab⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨he,Or.inl ⟨ha,hb⟩⟩
    · exact ⟨he,Or.inr ⟨ha,hb⟩⟩
  · rintro ⟨he,hxy | hyx⟩
    · exact ⟨he,x,hxy.1,y,hxy.2,rfl⟩
    · exact ⟨he,y,hyx.1,x,hyx.2,Sym2.eq_swap⟩

private theorem pay_cross {V : Finset ℕ} {E : Edges} {A : ℕ} (hv : Valid V E)
    (s : Spot V E A) : Cost (crossing E s.W s.H).val (2*(s.W ∪ s.H).card) := by
  apply bipartite_bound (s.W ∪ s.H)
  · intro x y hxy
    obtain ⟨he, h | h⟩ := (cross_iff ..).mp hxy
    · exact ⟨mem_union_left _ h.1, mem_union_right _ h.2, (hv x y he).2.2⟩
    · exact ⟨mem_union_right _ h.2, mem_union_left _ h.1, (hv x y he).2.2⟩
  · refine ⟨(s.W : Set ℕ), ?_⟩
    intro x y hxy
    change x ∈ s.W ↔ y ∉ s.W
    rcases ((cross_iff ..).mp hxy).2 with h | h
    · exact iff_of_true h.1 (disjoint_left.mp s.HW h.2)
    · exact iff_of_false (disjoint_left.mp s.HW h.2) (not_not_intro h.1)

/-- Removing the supported boundary does not change any edge with an end
in the reservoir. In particular the original expansion and degrees suffice. -/
private theorem router_off_cross {V : Finset ℕ} {E : Edges} {A : ℕ} (s : Spot V E A) :
    Router V (E \ crossing E s.W s.H) s.P s.W s.q := by
  have hq : 3 ≤ s.q := (by decide : 3 ≤ 10^6).trans s.qlarge
  have hn := (Nat.pow_pos (by omega : 0 < s.q)).trans_le s.room
  have heq (x : ℕ) (T : Finset ℕ) (hT : T ⊆ s.P) :
      neigh (E \ crossing E s.W s.H) x T = neigh E x T := by
    ext y
    rw [RouteOne.mem_neigh, RouteOne.mem_neigh, mem_sdiff]
    refine ⟨fun hy => ⟨hy.1,hy.2.1⟩, fun ⟨hy,he⟩ => ⟨hy,he,?_⟩⟩
    intro hb
    rcases ((cross_iff ..).mp hb).2 with h | h
    · exact disjoint_left.mp s.HP h.2 (hT hy)
    · exact disjoint_left.mp s.PW (hT hy) h.1
  apply RouteOne.router_of_expands hq hn (card_le_card s.Psub)
  · intro X hX hsmall
    simpa only [cutSize, heq _ _ (sdiff_subset : s.P \ X ⊆ s.P)] using s.expand X hX hsmall
  · intro x hx
    rw [heq _ _ Subset.rfl]
    exact s.nbrs _ hx

private theorem make_patch {V : Finset ℕ} {E : Edges} {A : ℕ} (hv : Valid V E)
    (s : Spot V E A) : ∃ (p : Patch V E) (t : ℕ), 0 < t ∧
    (p.kids.map weight).sum + t ≤ weight V ∧
    p.price ≤ (2 * (2*(1+A) + 200000)) * t ∧ 8*p.mark.card ≤ t := by
  classical
  let B := crossing E s.W s.H
  let E' := E \ B
  have hbE : B ⊆ E := filter_subset ..
  have hE' : E' ⊆ E := sdiff_subset
  have hv' := hv.mono_edges hE'
  let I := restrict E' s.W
  let J := restrict E' (V \ s.P) \ I
  have hi : I ⊆ E' := restrict_subset ..
  have hjsub : J ⊆ restrict E' (V \ s.P) := sdiff_subset
  have hj : J ⊆ E' := hjsub.trans (restrict_subset ..)
  have hji : Disjoint I J := disjoint_sdiff
  have hw : s.W ⊆ V \ s.P := fun _ hx => mem_sdiff.mpr ⟨s.Wsub hx, disjoint_left.mp s.PW.symm hx⟩
  have hjw : restrict J s.W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heJ, heW⟩ := mem_restrict.mp he
    obtain ⟨heR, hnI⟩ := mem_sdiff.mp heJ
    exact hnI (mem_restrict.mpr ⟨restrict_subset _ _ heR, heW⟩)
  have cut_bound : cutSize J s.W (V \ s.W) ≤ cutSize E s.W (V \ (s.P ∪ s.W ∪ s.H)) := by
    apply sum_le_sum
    intro x hx
    apply card_le_card
    intro y hy
    obtain ⟨hVy,eJ⟩ := RouteOne.mem_neigh.mp hy
    obtain ⟨he',_,hy'⟩ := mk_mem_restrict.mp (hjsub eJ)
    obtain ⟨he, hnB⟩ := mem_sdiff.mp he'
    have hyH : y ∉ s.H := fun hyH => hnB ((cross_iff ..).mpr ⟨he, Or.inl ⟨hx,hyH⟩⟩)
    obtain ⟨hyV,hyW⟩ := mem_sdiff.mp hVy
    have hout : y ∉ s.P ∪ s.W ∪ s.H := by
      simpa only [mem_union, not_or] using (And.intro (And.intro (mem_sdiff.mp hy').2 hyW) hyH)
    exact RouteOne.mem_neigh.mpr ⟨mem_sdiff.mpr ⟨hyV,hout⟩,he⟩
  obtain ⟨i,Z,hZ,hZsize,hic⟩ := inner_jobs V s.W s.P I s.q s.Wsub (hv'.restrict _) s.PW
    s.qlarge s.room s.Wlarge
  obtain ⟨o⟩ := outside_jobs V s.P s.W J s.q ((hv'.restrict _).mono_edges hjsub) hw hjw
    ((Nat.mul_le_mul_right _ cut_bound).trans s.diffuse) s.qlarge s.room s.Wlarge
  let bs := i.bs ++ o.bs
  have heqb : jobEdges bs = jobEdges i.bs + jobEdges o.bs := Inner.edges_append ..
  have hsub : jobEdges bs ≤ E'.val := by
    rw [heqb]
    calc
      _ ≤ I.val + J.val := add_le_add i.sub o.sub
      _ = (I.disjUnion J hji).val := rfl
      _ ≤ _ := val_le_iff.mpr (by rw [disjUnion_eq_union]; exact union_subset hi hj)
  obtain ⟨F,hF,hle,hpaid⟩ := join_batches hv' s.qlarge s.room (router_off_cross s) bs
    (fun ls hl => (List.mem_append.mp hl).elim (i.ok ls) (o.ok ls)) hsub
    (by have h := Nat.add_le_add i.total o.total; simpa only [bs,List.flatten_append,List.length_append,two_mul] using h)
    (fun ls hl => (List.mem_append.mp hl).elim (i.width ls) (o.width ls))
    (fun x => by have h := Nat.add_le_add (i.load x) (o.load x); simpa only [bs,Inner.ends_append,List.count_append,two_mul] using h)
  have hFdis : Disjoint B F := disjoint_sdiff.mono_right hF
  let mark := (s.P ∪ Z) ∪ o.mark
  have hz : mark.card ≤ s.P.card + Z.card + o.mark.card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  let p : Patch V E := {
    mark := mark
    used := B ∪ F
    price := 2*(s.W ∪ s.H).card + bs.length
    kids := o.kids
    mark_sub := union_subset (union_subset s.Psub (hZ.trans s.Wsub)) o.mark_sub
    used_sub := union_subset hbE (hF.trans hE')
    paid := (pay_cross hv s).union_of_disjoint hpaid hFdis
    kids_sub := o.kids_sub
    covers := by
      intro x y he
      by_cases hb : s(x,y) ∈ B
      · exact Or.inl (mem_union_left _ hb)
      by_cases hx : x ∈ s.P
      · exact Or.inr (Or.inl (mem_union_left _ (mem_union_left _ hx)))
      by_cases hy : y ∈ s.P
      · exact Or.inr (Or.inr (Or.inl (mem_union_left _ (mem_union_left _ hy))))
      have he' : s(x,y) ∈ E' := mem_sdiff.mpr ⟨he,hb⟩
      have inF : s(x,y) ∈ jobEdges i.bs ∨ s(x,y) ∈ jobEdges o.bs → s(x,y) ∈ B ∪ F := by
        intro h
        exact mem_union_right _ (Multiset.mem_of_le hle (heqb.symm ▸ Multiset.mem_add.mpr h))
      by_cases hI : s(x,y) ∈ I
      · rcases hic x y hI with h | hxZ | hyZ
        · exact Or.inl (inF (Or.inl h))
        · exact Or.inr (Or.inl (mem_union_left _ (mem_union_right _ hxZ)))
        · exact Or.inr (Or.inr (Or.inl (mem_union_left _ (mem_union_right _ hyZ))))
      · have hJ : s(x,y) ∈ J := mem_sdiff.mpr ⟨mk_mem_restrict.mpr
            ⟨he',mem_sdiff.mpr ⟨(hv x y he).1,hx⟩,mem_sdiff.mpr ⟨(hv x y he).2.1,hy⟩⟩, hI⟩
        rcases o.covers x y hJ with h | hxM | hyM | hk
        · exact Or.inl (inF (Or.inr h))
        · exact Or.inr (Or.inl (mem_union_right _ hxM))
        · exact Or.inr (Or.inr (Or.inl (mem_union_right _ hyM)))
        · exact Or.inr (Or.inr (Or.inr hk)) }
  have hq : 2 ≤ s.q := (by decide : 2 ≤ 10^6).trans s.qlarge
  have hqq : s.q * s.q ≤ s.q * s.W.card := calc
    _ = s.q^2 := (sq _).symm
    _ ≤ s.q^1000 := Nat.pow_le_pow_right (by omega) (by decide)
    s.q^1000 ≤ s.q * s.W.card := s.room.trans s.Wlarge
  have hw2 : 2 ≤ s.W.card := hq.trans (Nat.le_of_mul_le_mul_left hqq (by omega))
  have hWV := card_le_card s.Wsub
  have loss := o.loss
  refine ⟨p,s.W.card-1,by omega,?_,?_,?_⟩
  · change (o.kids.map weight).sum + _ ≤ V.card-1
    omega
  · change 2*(s.W ∪ s.H).card + bs.length ≤ _
    have h1 := (card_union_le s.W s.H).trans (Nat.add_le_add_left s.Hsmall _)
    have h2 := Nat.add_le_add i.batches o.batches
    rw [show bs.length = i.bs.length + o.bs.length from List.length_append]
    calc
      _ ≤ 2*(s.W.card+A*s.W.card) + (100000*s.W.card+100000*s.W.card) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
      _ = (2*(1+A)+200000)*s.W.card := by ring
      _ ≤ (2*(1+A)+200000)*(2*(s.W.card-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · change 8*mark.card ≤ _
    have := s.Psmall
    have := o.small
    omega

end EG

/-- Dense nodes retire the guarded set at linear cost in the retired weight. -/
theorem EG.dense_steps : EG.DenseSteps := by
  obtain ⟨A,N,h⟩ := EG.spot_exists
  refine ⟨2 * (2*(1+A) + 200000),N,?_⟩
  intro V E hv hn hd
  obtain ⟨s⟩ := h V E hv hn hd
  exact EG.make_patch hv s
