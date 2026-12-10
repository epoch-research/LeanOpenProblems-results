import Submission.LargeShift

/-! # A static host graph of markers with frozen histories -/

namespace Erdos595.Static

open Erdos595.Sizes

universe u

abbrev Master (A I L : Type u) := A → (I ↪ L)
abbrev Slot (A I L : Type u) [LT I] := Tag I × Master A I L

structure Frame (A I L J : Type u) [LT I] where
  e : I ↪ L
  phi : Slot A I L ↪ J

structure Point (A I L J : Type u) [LT A] [LT I] where
  age : A
  hist : (b : A) → b < age → Frame A I L J
  key : L
  twin : J

variable {A I L J : Type u} [LinearOrder A] [LinearOrder I]

def Below (x y : Point A I L J) : Prop :=
  ∃ h : x.age < y.age,
    (∀ b hb, x.hist b hb = y.hist b (lt_trans hb h)) ∧
      ∃ (t : Tag I) (m : Master A I L),
        (∀ b hb, m b = (y.hist b hb).e) ∧
        x.twin = (y.hist x.age h).phi (t,m) ∧
        x.key = m x.age t.tgt ∧
        y.key = m y.age t.src

def graph (A I L J : Type u) [LinearOrder A] [LinearOrder I] :
    SimpleGraph (Point A I L J) where
  Adj x y := Below x y ∨ Below y x
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun x h => lt_irrefl x.age ((h.elim id id).choose)⟩

/-- The tag and master slot used to attach an old vertex to an apex. -/
private structure Witness (x v : Point A I L J) where
  age_lt : x.age < v.age
  prefix_eq : ∀ b hb, x.hist b hb = v.hist b (lt_trans hb age_lt)
  tag : Tag I
  m : Master A I L
  frozen : ∀ b hb, m b = (v.hist b hb).e
  tw : x.twin = (v.hist x.age age_lt).phi (tag,m)
  lo : x.key = m x.age tag.tgt
  hi : v.key = m v.age tag.src

private noncomputable def witness {x v : Point A I L J} (h : Below x v) : Witness x v :=
  Classical.choice <| by
    rcases h with ⟨hx,hp,t,m,hf,ht,hl,hr⟩
    exact ⟨⟨hx,hp,t,m,hf,ht,hl,hr⟩⟩

/-- Adjacency between two lower neighbors implies a shift of their assigned tags.
Uniqueness of the slot is enforced by `phi`; uniqueness of its index at the
middle vertex's age is enforced by `e`. -/
private theorem shift_of_below {x y v : Point A I L J} (wx : Witness x v) (wy : Witness y v)
    (h : Below x y) : wx.tag.src = wy.tag.tgt := by
  rcases h with ⟨hxy,_,t,m,_,ht,_,hk⟩
  rw [wy.prefix_eq x.age hxy] at ht
  have hp : (wx.tag,wx.m) = (t,m) := (v.hist x.age wx.age_lt).phi.injective (wx.tw.symm.trans ht)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  apply (v.hist y.age wy.age_lt).e.injective
  calc (v.hist y.age wy.age_lt).e wx.tag.src = wx.m y.age wx.tag.src := by rw [wx.frozen y.age wy.age_lt]
       _ = y.key := hk.symm
       _ = wy.m y.age wy.tag.tgt := wy.lo
       _ = _ := by rw [wy.frozen y.age wy.age_lt]

private theorem shift_of_adj {x y v : Point A I L J} (wx : Witness x v) (wy : Witness y v)
    (h : (graph A I L J).Adj x y) : wx.tag.src = wy.tag.tgt ∨ wy.tag.src = wx.tag.tgt := by
  rcases h with h|h
  · exact Or.inl (shift_of_below wx wy h)
  · exact Or.inr (shift_of_below wy wx h)

theorem graph_four_free (A I L J : Type u) [LinearOrder A] [LinearOrder I] :
    (graph A I L J).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨v,hv,hmax⟩ := s.exists_max_image Point.age (Finset.card_pos.mp (by rw [hs.card_eq]; decide))
  have lower {x} (hx : x ∈ s.erase v) : Below x v := by
    rcases Finset.mem_erase.mp hx with ⟨hne,hxs⟩
    rcases hs.isClique hxs hv hne with h|h
    · exact h
    · exact (not_lt_of_ge (hmax x hxs) h.choose).elim
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := SimpleGraph.is3Clique_iff.mp (hs.erase_of_mem hv)
  let wa := witness (lower (x := a) (by simp [he]))
  let wb := witness (lower (x := b) (by simp [he]))
  let wc := witness (lower (x := c) (by simp [he]))
  have ha := wa.tag.lt
  have hb := wb.tag.lt
  have hc := wc.tag.lt
  rcases shift_of_adj wa wb hab with h₁|h₁ <;>
      rcases shift_of_adj wa wc hac with h₂|h₂ <;>
      rcases shift_of_adj wb wc hbc with h₃|h₃ <;> grind [lt_trans, lt_irrefl]

end Erdos595.Static
