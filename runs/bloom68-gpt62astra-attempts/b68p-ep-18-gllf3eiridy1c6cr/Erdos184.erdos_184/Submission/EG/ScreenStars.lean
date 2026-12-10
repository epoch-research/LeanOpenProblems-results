import Submission.EG.Toolbox
import Submission.EG.SelectorHall

/-! # Greedy reservation of private star ends

The reservation uses only the neighbor lists, not the ambient scale. Each failed
hub has fewer than `t` neighbors outside the final reserved set: adding private
ends later can only decrease its number of exceptions.
-/

namespace EG.Screen
open Finset

/-- On disjoint sides the orientation of an undirected crossing edge is unique. -/
theorem card_cross_eq_sum (H : Ed) {A B : Vs} (hab : Disjoint A B) :
    (cross H A B).card = ∑ x ∈ A, (nbr H B x).card := by
  classical
  let I := Selector.incidences A (nbr H B)
  let edge (p : ℕ × ℕ) := s(p.1,p.2)
  have heq : cross H A B = I.image edge := by
    ext e
    constructor
    · intro h
      obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨(x,y), Selector.mem_incidences.mpr ⟨hx,mem_filter.mpr ⟨hy,he⟩⟩,rfl⟩
    · intro h
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy⟩ := Selector.mem_incidences.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2,x,hx,y,(mem_filter.mp hy).1,rfl⟩
  have hinj : Set.InjOn edge I := by
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
    change s(x,y) = s(u,v) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (disjoint_left.mp hab (Selector.mem_incidences.mp hp).1
        (mem_filter.mp (Selector.mem_incidences.mp hq).2).1).elim
  rw [heq, card_image_of_injOn hinj]
  exact Selector.card_incidences ..

noncomputable def high (H : Ed) (A B : Vs) (d : ℕ) : Vs :=
  A.filter fun x => d < (nbr H B x).card

/-- Charge the high rows to distinct incident edges (likewise for columns). -/
theorem high_cost (H : Ed) {A B : Vs} (hab : Disjoint A B) (d : ℕ) :
    d * (high H A B d).card ≤ H.card := by
  calc
    _ = ∑ _x ∈ high H A B d, d := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ high H A B d, (nbr H B x).card :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ = (cross H (high H A B d) B).card :=
      (card_cross_eq_sum H (hab.mono_left (filter_subset ..))).symm
    _ ≤ _ := card_le_card (filter_subset ..)

/-- A family of successful hubs with private lists. The failed columns need
only the edges to still-unreserved ends paid for as singletons. -/
structure Reservation (A : Vs) (N : ℕ → Vs) (t : ℕ) where
  Y : Vs
  sub : Y ⊆ A
  fan : ℕ → Vs
  allowed : ∀ y ∈ Y, fan y ⊆ N y
  fanCard : ∀ y ∈ Y, (fan y).card = t
  privateEnds : (Y : Set ℕ).PairwiseDisjoint fan
  failed : ∀ y ∈ A \ Y, (N y \ Y.biUnion fan).card < t

/-- Process one new hub after the previous reservations. In the success case
old lists stay fixed and all old failure bounds persist. -/
theorem reserve (A : Vs) (N : ℕ → Vs) (t : ℕ) : Nonempty (Reservation A N t) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨⟨∅,Subset.rfl,fun _ => ∅,by simp,by simp,by simp,by simp⟩⟩
  | @insert a A ha ih =>
    obtain ⟨r⟩ := ih
    by_cases h : t ≤ (N a \ r.Y.biUnion r.fan).card
    · obtain ⟨l,hl,hlc⟩ := exists_subset_card_eq h
      let f (i : ℕ) := if i = a then l else r.fan i
      have hfa : f a = l := by simp [f]
      have hold {i : ℕ} (hi : i ∈ r.Y) : f i = r.fan i := by
        dsimp only [f]; exact if_neg (fun e : i = a => ha (e ▸ r.sub hi))
      have hused : (insert a r.Y).biUnion f = l ∪ r.Y.biUnion r.fan := by
        rw [biUnion_insert,hfa,biUnion_congr rfl (fun i hi => hold hi)]
      refine ⟨⟨insert a r.Y,insert_subset_insert _ r.sub,f,?_,?_,?_,?_⟩⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hY
        · exact hfa ▸ hl.trans sdiff_subset
        · rw [hold hY]; exact r.allowed i hY
      · intro i hi
        rcases mem_insert.mp hi with rfl | hY
        · rwa [hfa]
        · rw [hold hY]; exact r.fanCard i hY
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        constructor
        · intro i hi j hj hij
          change Disjoint (f i) (f j)
          rw [hold hi, hold hj]; exact r.privateEnds hi hj hij
        · intro i hi _
          rw [hfa,hold hi]
          exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hl hx)).2 (mem_biUnion.mpr ⟨i,hi,hx'⟩)
      · intro i hi
        obtain ⟨hi,hnot⟩ := mem_sdiff.mp hi
        have hn : i ≠ a := fun e => hnot (mem_insert.mpr (.inl e))
        have hfail := r.failed i (mem_sdiff.mpr ⟨(mem_insert.mp hi).resolve_left hn,
          fun hY => hnot (mem_insert_of_mem hY)⟩)
        rw [hused]
        exact (card_le_card (Finset.sdiff_subset_sdiff_right (N i) subset_union_right)).trans_lt hfail
    · refine ⟨⟨r.Y,r.sub.trans (subset_insert ..),r.fan,r.allowed,r.fanCard,r.privateEnds,?_⟩⟩
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      rcases mem_insert.mp hi with rfl | hA
      · exact Nat.lt_of_not_ge h
      · exact r.failed i (mem_sdiff.mpr ⟨hA,hn⟩)

/-- Pay only for the exceptions of failed hubs. -/
theorem Reservation.exception_cost {A Q : Vs} {H : Ed} {t : ℕ}
    (r : Reservation A (nbr H Q) t) (haq : Disjoint A Q) :
    (cross H (A \ r.Y) (Q \ r.Y.biUnion r.fan)).card ≤ t*A.card := by
  rw [card_cross_eq_sum H (haq.mono sdiff_subset sdiff_subset)]
  have heq (y : ℕ) : nbr H (Q \ r.Y.biUnion r.fan) y = nbr H Q y \ r.Y.biUnion r.fan := by
    ext; simp only [nbr,mem_filter,mem_sdiff]; tauto
  calc
    _ ≤ ∑ _y ∈ A \ r.Y, t := sum_le_sum fun y hy => by rw [heq]; exact (r.failed y hy).le
    _ = t*(A \ r.Y).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sdiff_subset)

/-- Removing the entire successful stars (not just their private fans) and the
exceptions leaves high exterior hubs with no neighbors outside the marks. -/
theorem residual_degrees (H : Ed) (Q U Y L B : Vs) (d : ℕ)
    (hm : high H Q U d ⊆ B) (hl : L ⊆ B) :
    let single := cross H (high H U Q d \ Y) (Q \ L)
    let taken := cross H Y Q
    let G := H \ (single ∪ taken)
    (∀ x ∈ Q \ B, (nbr G U x).card ≤ d) ∧
      ∀ y ∈ U, (nbr G (Q \ B) y).card ≤ d := by
  intro single taken G
  have hmono {C D : Vs} (h : C ⊆ D) (v : ℕ) : nbr G C v ⊆ nbr H D v := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h hx,(mem_sdiff.mp he).1⟩
  constructor
  · intro x hx
    apply (card_le_card (hmono Subset.rfl x)).trans
    exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (hm (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  · intro y hy
    by_cases hh : d < (nbr H Q y).card
    · suffices h : nbr G (Q \ B) y = ∅ by simp [h]
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hg⟩ := mem_filter.mp hx
      obtain ⟨hxQ,hxB⟩ := mem_sdiff.mp hx
      obtain ⟨he,hn⟩ := mem_sdiff.mp hg
      apply hn
      by_cases hY : y ∈ Y
      · exact mem_union_right _ (adj_cross.mpr ⟨he,.inl ⟨hY,hxQ⟩⟩)
      · exact mem_union_left _ (adj_cross.mpr ⟨he,.inl ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy,hh⟩,hY⟩,
          mem_sdiff.mpr ⟨hxQ,fun h => hxB (hl h)⟩⟩⟩)
    · exact (card_le_card (hmono sdiff_subset y)).trans (le_of_not_gt hh)

end EG.Screen
