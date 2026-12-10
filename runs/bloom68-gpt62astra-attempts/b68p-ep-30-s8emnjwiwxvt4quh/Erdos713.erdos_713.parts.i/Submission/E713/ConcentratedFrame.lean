import Submission.E713.ConcentratedCounts

/-! # Placing the gadget frame on two banks of stars

Using the entire frame type to *name* leaves lets us use the same star size
at every step, leaving unused slots. A matched left partner uses the star
rooted at its prescribed right partner. Its leaf name remains its own.
-/
namespace E713.Pack.Conc
open SimpleGraph Finset Gadget
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def leftOwner (v : FrameV) : FrameV :=
  if h : ∃ i : Incidence, matchLeft i.val.1 i.val.2 = v then matchRight h.choose.val.1 h.choose.val.2 else v

private theorem owner_match (l : Fin 7) (r : Fin 9) (inc : incD l r) :
    leftOwner (matchLeft l r) = matchRight l r := by
  let i : Incidence := ⟨(l,r),inc⟩
  have h : ∃ j : Incidence, matchLeft j.val.1 j.val.2 = matchLeft l r := ⟨i,rfl⟩
  rw [leftOwner,dif_pos h,show h.choose = i from matchLeft_injective h.choose_spec]

private abbrev Slots := Bool × FrameV × Option FrameV

private noncomputable def location : FrameV → Slots
  | v@(.inl (.inl _,p)) => (decide (p ≠ 0),leftOwner v,some v)
  | v@(.inl (.inr _,p)) => (decide (p ≠ 0),v,none)
  | v@(.inr (k,e)) => (e,parent k e,some v)

private noncomputable def loc : FrameV ↪ Slots := ⟨location,by
  apply Function.LeftInverse.injective (g := fun x : Slots => x.2.2.getD x.2.1)
  rintro (⟨(_|_),p⟩|⟨k,e⟩) <;> rfl⟩

private theorem loc_left (l : Fin 7) (r : Fin 9) (inc : incD l r) :
    loc (matchLeft l r) = (true,matchRight l r,some (matchLeft l r)) := by
  change (decide ((leftSlot l r).succ ≠ 0),leftOwner (matchLeft l r),_) = _
  simp [owner_match l r inc]; rfl

private theorem loc_right (l : Fin 7) (r : Fin 9) :
    loc (matchRight l r) = (true,matchRight l r,none) := by
  change (decide ((rightSlot l r).succ ≠ 0),_,_) = _; simp; rfl

private theorem loc_parent (k : ChildKey) (e : Bool) : loc (parent k e) = (e,parent k e,none) := by
  cases e <;> simp [loc,location,parent,port,portNo,pick]

/-- All host edges of the frame are spokes or the incidence matching. The two
terminals at each pin are leaves from the early and late families, respectively. -/
theorem frame_of_banks {F : V → V → Prop} (g : (Bool × FrameV × Option FrameV) ↪ V)
    (adj : ∀ b j i, G.Adj (g (b,j,none)) (g (b,j,some i)))
    (link : ∀ a i b j, F (g (false,a,some i)) (g (true,b,some j))) :
    ∃ v : FrameV ↪ V,
      (∀ l r, incD l r → G.Adj (v (matchLeft l r)) (v (matchRight l r))) ∧
      (∀ k e, G.Adj (v (parent k e)) (v (child k e))) ∧
      ∀ k, F (v (terminal k false)) (v (terminal k true)) := by
  refine ⟨loc.trans g,?_,?_,?_⟩
  · intro l r inc; change G.Adj (g (loc _)) (g (loc _)); rw [loc_left l r inc,loc_right]; exact (adj ..).symm
  · intro k e; change G.Adj (g (loc _)) (g (loc _)); rw [loc_parent]; exact adj ..
  · rintro (⟨l,j⟩|k)
    · change F (g (false,_,some _)) (g (decide (j.succ ≠ 0),_,some _)); simp only [Fin.succ_ne_zero,ne_eq,not_false_eq_true,decide_true]; exact link ..
    · exact link ..

/-- An upper bound for the union of the frame and all previously reserved pin interiors. -/
def pinBudget := Fintype.card FrameV + Fintype.card BottomKey * Fintype.card PinV

set_option maxRecDepth 4096 in
/-- Place the pin interiors one at a time, never moving a frame vertex. -/
theorem copy_of_robust_frame (v : FrameV ↪ V)
    (matching : ∀ l r, incD l r → G.Adj (v (matchLeft l r)) (v (matchRight l r)))
    (spoke : ∀ k e, G.Adj (v (parent k e)) (v (child k e)))
    (makePin : ∀ k (Z : Finset V), Z.card ≤ pinBudget →
      ∃ P : PinAt G (v (terminal k false)) (v (terminal k true)), Disjoint (univ.map P.inside) Z) : H ⊑ G := by
  let T (k : BottomKey) := PinAt G (v (terminal k false)) (v (terminal k true))
  let foot (k : BottomKey) (p : T k) := univ.map p.inside
  let Z := univ.map v
  have inZ (z : FrameV) : v z ∈ Z := mem_map.mpr ⟨z,mem_univ z,rfl⟩
  have sel (s : Finset BottomKey) : ∃ f : ∀ k, T k, (∀ k ∈ s, Disjoint (foot k (f k)) Z) ∧
      (s : Set BottomKey).PairwiseDisjoint (fun k => foot k (f k)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun k => (makePin k ∅ (by simp)).choose,by simp,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f,out,sep⟩ := ih
      let U := s.biUnion fun k => foot k (f k)
      have sz : U.card ≤ Fintype.card BottomKey * Fintype.card PinV := card_biUnion_le.trans (by
        simpa [foot] using Nat.mul_le_mul_right (Fintype.card PinV) (card_le_univ s))
      have bound : (Z ∪ U).card ≤ pinBudget := (card_union_le ..).trans (by simpa [Z,pinBudget] using Nat.add_le_add_left sz (Fintype.card FrameV))
      obtain ⟨p,h⟩ := makePin a (Z ∪ U) bound
      obtain ⟨out',apart⟩ := disjoint_union_right.mp h
      let g := Function.update f a p
      have ga : g a = p := Function.update_self ..
      have old {j : BottomKey} (hj : j ∈ s) : g j = f j := by
        have hn : j ≠ a := fun e => ha (e ▸ hj)
        exact Function.update_of_ne hn ..
      refine ⟨g,?_,?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|hj
        · rw [ga]; exact out'
        · rw [old hj]; exact out j hj
      · rw [coe_insert,Set.pairwiseDisjoint_insert]
        refine ⟨?_,?_⟩
        · intro j hj k hk ne; change Disjoint (foot j (g j)) (foot k (g k)); rw [old hj,old hk]; exact sep hj hk ne
        · intro j hj _; rw [ga,old hj]
          exact disjoint_of_subset_right (subset_biUnion_of_mem (fun k => foot k (f k)) hj) apart
  obtain ⟨f,out,sep⟩ := sel univ
  have inside (k : BottomKey) (q : PinV) : (f k).inside q ∈ foot k (f k) := mem_map_of_mem (f k).inside (mem_univ q)
  refine ⟨copyOfPins v f ?_ ?_ matching spoke⟩
  · intro k q z he; apply Finset.disjoint_left.mp (out k (mem_univ k)) (inside k q)
    exact he.symm ▸ inZ z
  · intro k k' ne q q' he
    have dis : Disjoint (foot k (f k)) (foot k' (f k')) := sep (mem_univ k) (mem_univ k') ne
    apply Finset.disjoint_left.mp dis (inside k q); rw [he]; exact inside k' q'

end E713.Pack.Conc
