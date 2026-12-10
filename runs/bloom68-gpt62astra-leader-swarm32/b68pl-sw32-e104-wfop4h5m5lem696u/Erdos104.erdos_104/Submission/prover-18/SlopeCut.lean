import FormalConjecturesUtil
/-! # A directed cut retaining a quarter of actual marks -/
namespace Erdos104.PrefixRosters
open Finset
private theorem good_choices {K : Type*} [DecidableEq K] (W : Finset K) {a b : K}
    (ha : a∈W) (hb : b∈W) (h : a≠b) :
    W.powerset.card ≤ 4*(W.powerset.filter (fun v => a∈v ∧ b∉v)).card := by
  classical
  let D := (W.erase a).erase b
  have Wb := mem_erase.mpr ⟨Ne.symm h,hb⟩
  have hA : a∉D := by simp [D]
  have hB : b∉D := by simp [D]
  have num : D.card+2=W.card := by
    have k1 := card_erase_add_one ha; have k2 := card_erase_add_one Wb
    dsimp [D]; omega
  have inj : Set.InjOn (insert a) (D.powerset : Set (Finset K)) := by
    intro j hj k hk he
    have ac := fun {s : Finset K} (hs : s∈D.powerset) => fun haa => hA (mem_powerset.mp hs haa)
    simpa only [erase_insert_eq_erase,erase_eq_of_notMem (ac hj),erase_eq_of_notMem (ac hk)] using congrArg (fun s:Finset K=>s.erase a) he
  have inc : D.powerset.image (insert a) ⊆ W.powerset.filter (fun v => a∈v ∧ b∉v) := by
    intro v hv; obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    have sub := mem_powerset.mp hs
    have dw : D⊆W := (erase_subset ..).trans (erase_subset ..)
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (sub.trans dw)),mem_insert_self ..,
      fun hin => (mem_insert.mp hin).elim h.symm (fun hbs => hB (sub hbs))⟩
  calc
    _ = 4*D.powerset.card := by rw [card_powerset,card_powerset,←num,pow_add]; ring
    _ = 4*(D.powerset.image (insert a)).card := by rw [card_image_of_injOn inj]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card inc)

/-- A single directed cut controls all A×B comparisons on the complete induced label
rosters, at a factor four in true mark count. Works even for heavily repeated slopes. -/
theorem orient {E K : Type*} [DecidableEq K] (M : Finset E) (x y : E→K)
    (transv : ∀e∈M, x e≠y e) : ∃ N⊆M, M.card≤4*N.card ∧ ∀i∈N,∀j∈N,x i≠y j := by
  classical
  let W := (M.image x)∪(M.image y)
  let R (e : E) (v : Finset K) := x e∈v ∧ y e∉v
  have local_ (e : E) (he : e∈M) : W.powerset.card ≤ 4*(bipartiteAbove R W.powerset e).card :=
    good_choices W (mem_union_left _ (mem_image_of_mem x he)) (mem_union_right _ (mem_image_of_mem y he)) (transv e he)
  obtain ⟨v,hv,best⟩ := W.powerset.exists_max_image (fun s=>(bipartiteBelow R M s).card) (powerset_nonempty W)
  let N := bipartiteBelow R M v
  have hN : M.card ≤ 4*N.card := by
    apply Nat.le_of_mul_le_mul_right (c:=W.powerset.card) _ (card_pos.mpr (powerset_nonempty W))
    calc
      _ ≤ ∑e∈M,4*(bipartiteAbove R W.powerset e).card := M.card_nsmul_le_sum _ _ local_
      _ = 4*∑w∈W.powerset,(bipartiteBelow R M w).card := by rw [←mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      _ ≤ 4*(W.powerset.card*N.card) := by gcongr; exact W.powerset.sum_le_card_nsmul _ _ best
      _ = _ := by ring
  refine ⟨N,(fun e he => ((mem_bipartiteBelow R).mp he).1),hN,?_⟩
  intro i hi j hj eq
  have h1 := ((mem_bipartiteBelow R).mp hi).2.1; have h2 := ((mem_bipartiteBelow R).mp hj).2.2
  exact h2 (eq ▸ h1)

end Erdos104.PrefixRosters
