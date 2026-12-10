import Submission.HTPatchPlantCore713

/-! Extend the separated core by increasing twig depth. The inductive invariant
keeps each occupied vertex in its sorted pool and records the oriented edge to
its parent. Every level is packed against all previously used actual labels. -/
open Finset
open scoped Classical
namespace HTTrain713.Plant

private def depth {h} : Twig h → ℕ
  | .root => 0 | .one _ => 1 | .two _ _ => 2 | .three _ _ _ => 3

private def predTwig {h} : Twig h → Twig h
  | .root | .one _ => .root | .two i _ => .one i | .three i j _ => .two i j
private def parent {b h} (z : Place b h) : Place b h := (z.1, predTwig z.2)

private theorem root_of_depth_zero {h} {u : Twig h} (hu : depth u ≤ 0) : u = .root := by
  cases u <;> simp_all [depth]
private theorem depth_le_three {h} (u : Twig h) : depth u ≤ 3 := by
  cases u <;> norm_num [depth]
private theorem depth_parent {b h} (z : Place b h) (hz : 0 < depth z.2) :
    depth (parent z).2 + 1 = depth z.2 := by
  rcases z with ⟨a,u⟩; cases u <;> simp_all [depth,parent,predTwig]
private theorem parent_side {b h} (z : Place b h) (hz : 0 < depth z.2) :
    left (parent z) = !(left z) := by
  rcases z with ⟨a,u⟩
  cases a <;> cases u <;> simp_all [depth,parent,predTwig,left,Core.left,Twig.even]
private theorem root_side {b h} (a : Core b) : left (a, (Twig.root : Twig h)) = a.left := by
  cases a <;> rfl
private theorem parent_of_next {h} {u v : Twig h} (e : Next u v) : predTwig v = u ∧ 0 < depth v := by
  cases e <;> exact ⟨rfl, by norm_num [depth]⟩

private def inPool {V : Type*} (X Y : Finset V) (side : Bool) (x : V) :=
  if side then x ∈ X else x ∈ Y
private def facing {V : Type*} (R : V → V → Prop) (side : Bool) (x p : V) :=
  if side then R x p else R p x

private theorem child_choice {V : Type*} {R : V → V → Prop} {X Y : Finset V} {t}
    (hm : MinPool R X Y t) (s : Bool) (p : V) (hp : inPool X Y (!s) p)
    (B : Finset V) (hB : B.card ≤ t) :
    ∃ x, (inPool X Y s x ∧ facing R s x p) ∧ x ∉ B := by
  cases s with
  | false =>
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt (hm.1 p hp))
    exact ⟨x,mem_filter.mp hx,hn⟩
  | true =>
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt (hm.2 p hp))
    exact ⟨x,mem_filter.mp hx,hn⟩

theorem plant_trees {V : Type*} [Fintype V] {b h c t} {R C : V → V → Prop}
    {X Y : Finset V} (hsym : ∀ ⦃x y⦄, C x y → C y x) (hdeg : ∀ x, (univ.filter (C x)).card ≤ c)
    (ht : Fintype.card (Place b h) * c ≤ t) (hm : MinPool R X Y t) (core : CoreData b R C X Y) :
    Nonempty (SupportCopy b h R C) := by
  classical
  let zone (d : ℕ) : Set (Place b h) := {z | depth z.2 ≤ d}
  have go (d : ℕ) : ∃ f : Place b h → V, (∀ a, f (a,.root) = core.pt a) ∧ SepOn C (zone d) f ∧
      ∀ z ∈ zone d, inPool X Y (left z) (f z) ∧
        (0 < depth z.2 → facing R (left z) (f z) (f (parent z))) := by
    induction d with
    | zero =>
      refine ⟨fun z => core.pt z.1, fun _ => rfl, ?_, ?_⟩
      · rintro ⟨a,u⟩ ha ⟨z,v⟩ hz ne
        obtain rfl := root_of_depth_zero ha
        obtain rfl := root_of_depth_zero hz
        exact core.sep (fun he => ne (congrArg (fun k => (k,Twig.root)) he))
      · rintro ⟨a,u⟩ ha
        obtain rfl := root_of_depth_zero ha
        refine ⟨?_,by simp [depth]⟩
        rw [root_side]; exact core.pool a
    | succ d ih =>
      obtain ⟨f,hroot,hsep,ok⟩ := ih
      let I := {z : Place b h // depth z.2 = d+1}
      have hnot (i : I) : i.val ∉ zone d := by
        change ¬ depth i.val.2 ≤ d; rw [i.property]; omega
      have cover (z) (hz : z ∈ zone (d+1)) : z ∈ zone d ∨ ∃ i : I, i.val = z := by
        by_cases ho : z ∈ zone d
        · exact Or.inl ho
        · change ¬ depth z.2 ≤ d at ho
          change depth z.2 ≤ d+1 at hz
          exact Or.inr ⟨⟨z,by omega⟩,rfl⟩
      have up_old (z) (hp : 0 < depth z.2) (hz : z ∈ zone (d+1)) : parent z ∈ zone d := by
        have eq := depth_parent z hp
        change depth z.2 ≤ d+1 at hz
        change depth (parent z).2 ≤ d; omega
      let Q (i : I) (x : V) := inPool X Y (left i.val) x ∧ facing R (left i.val) x (f (parent i.val))
      obtain ⟨g,keep,added,sep⟩ := pack_points hsym hdeg ht (zone d) (zone (d+1)) f hsep
        (fun i : I => i.val) Subtype.val_injective hnot cover Q (by
          intro i B hB
          have hp : 0 < depth i.val.2 := i.property.symm ▸ Nat.zero_lt_succ d
          have hz : i.val ∈ zone (d+1) := i.property.le
          have hpool := (ok _ (up_old i.val hp hz)).1
          rw [parent_side i.val hp] at hpool
          exact child_choice hm _ _ hpool B hB)
      refine ⟨g,fun a => (keep (a,.root) (Nat.zero_le d)).trans (hroot a),sep,?_⟩
      intro z hz
      rcases cover z hz with ho | ⟨i,rfl⟩
      · obtain ⟨hp,he⟩ := ok z ho
        refine ⟨by rwa [keep z ho], ?_⟩
        intro hpos
        rw [keep z ho, keep _ (up_old z hpos hz)]
        exact he hpos
      · obtain ⟨hp,he⟩ := added i
        refine ⟨hp, ?_⟩
        intro hpos
        rw [keep _ (up_old i.val hpos hz)]
        exact he
  obtain ⟨f,hroot,hsep,ok⟩ := go 3
  have full (z : Place b h) : z ∈ zone 3 := depth_le_three z.2
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro a z ne; exact hsep (full a) (full z) ne
  · rintro ⟨⟨a,u⟩,hl⟩ ⟨⟨z,v⟩,hr⟩ hs
    change (u = .root ∧ v = .root ∧ CoreStep a z) ∨ (a = z ∧ (Next u v ∨ Next v u)) at hs
    rcases hs with ⟨rfl,rfl,he⟩ | ⟨rfl,he|he⟩
    · change R (f (a,.root)) (f (z,.root))
      rw [hroot,hroot]; exact core.edge he
    · obtain ⟨hp,hn⟩ := parent_of_next he
      have hed := (ok (a,v) (full _)).2 hn
      rw [hr] at hed
      change R (f (a,predTwig v)) (f (a,v)) at hed
      rwa [hp] at hed
    · obtain ⟨hp,hn⟩ := parent_of_next he
      have hed := (ok (a,u) (full _)).2 hn
      rw [hl] at hed
      change R (f (a,u)) (f (a,predTwig u)) at hed
      rwa [hp] at hed

end HTTrain713.Plant
