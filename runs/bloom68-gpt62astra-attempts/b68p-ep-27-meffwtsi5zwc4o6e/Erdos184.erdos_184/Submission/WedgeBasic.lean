import Submission.Frame

/-! Physical wedges and the edge-disjoint pairing at exterior centers. -/
namespace EG.Wedge

/-- An oriented wedge; the orientation just specifies which end starts a row. -/
structure Fork where
  x : ℕ
  w : ℕ
  y : ℕ
  deriving DecidableEq

namespace Fork

def body (a : Fork) : ES := {s(a.x,a.w), s(a.y,a.w)}
def sites (a : Fork) : VS := {a.x, a.w, a.y}

structure Good (a : Fork) (B : ES) (X g : VS) : Prop where
  left : a.x ∈ g
  right : a.y ∈ g
  outside : a.w ∉ X
  ne : a.x ≠ a.y
  sub : a.body ⊆ B

lemma Good.mono {a : Fork} {A B : ES} {X g : VS} (h : a.Good A X g) (s : A ⊆ B) :
    a.Good B X g := { h with sub := h.sub.trans s }

@[simp] lemma verts_body (a : Fork) : verts a.body = a.sites := by
  ext v; simp [verts, body, sites, Sym2.mem_iff]; tauto

lemma left_mem (a : Fork) : s(a.x,a.w) ∈ a.body := Finset.mem_insert_self ..
lemma right_mem (a : Fork) : s(a.y,a.w) ∈ a.body := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

end Fork

abbrev bodies (T : Finset Fork) : ES := T.biUnion Fork.body
abbrev sites (T : Finset Fork) : VS := T.biUnion Fork.sites

lemma verts_bodies (T : Finset Fork) : verts (bodies T) = sites T := by
  ext v; simp [verts, bodies, sites, Finset.biUnion_biUnion, ← Fork.verts_body]

/-- The spent reserve consists only of actual spokes from `A` to `Z`. -/
def Spokes (A Z : VS) (U : ES) : Prop := ∀ e ∈ U, ∃ x ∈ A, ∃ z ∈ Z, e = s(x,z)

lemma Spokes.mono {A T Z : VS} {U : ES} (h : Spokes A Z U) (s : A ⊆ T) : Spokes T Z U := by
  intro e he; obtain ⟨x,hx,hz⟩ := h e he; exact ⟨x,s hx,hz⟩

lemma Spokes.union {A Z : VS} {U V : ES} (h : Spokes A Z U) (k : Spokes A Z V) :
    Spokes A Z (U ∪ V) := fun e he ↦ (Finset.mem_union.mp he).elim (h e) (k e)

lemma Spokes.disjoint {A T Z : VS} {U V : ES} (h : Spokes A Z U) (k : Spokes T Z V)
    (apart : Disjoint A T) (offZ : Disjoint A Z) : Disjoint U V := by
  apply Finset.disjoint_left.mpr; intro e he hf
  obtain ⟨x,hx,z,_,rfl⟩ := h e he
  obtain ⟨y,hy,t,ht,eq⟩ := k _ hf
  rcases Sym2.eq_iff.mp eq with eq | eq
  · exact Finset.disjoint_left.mp apart hx (eq.1 ▸ hy)
  · exact Finset.disjoint_left.mp offZ hx (eq.1 ▸ ht)

/-- Keep selecting pairs at any center still having two different neighbors.
The remainder equation, not just a count, leaves every unpaired edge in the body. -/
lemma pairUp (B : ES) (X g : VS) :
    ∃ T : Finset Fork, (∀ a ∈ T, a.Good B X g) ∧ (T : Set Fork).PairwiseDisjoint Fork.body ∧
      ∀ w ∉ X, (Thin.nb (B \ bodies T) w g).card ≤ 1 := by
  classical
  by_cases done : ∀ w ∉ X, (Thin.nb B w g).card ≤ 1
  · exact ⟨∅, by simp, by simp, by simpa using done⟩
  push Not at done
  obtain ⟨w, hw, hmany⟩ := done
  obtain ⟨x,y,hx,hy,ne⟩ := Finset.one_lt_card_iff.mp hmany
  obtain ⟨hx, ex⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, ey⟩ := Finset.mem_filter.mp hy
  let a := Fork.mk x w y
  have ha : a.Good B X g := ⟨hx, hy, hw, ne, by
    simp only [a, Fork.body, Finset.insert_subset_iff, Finset.singleton_subset_iff];
    exact ⟨Sym2.eq_swap ▸ ex, Sym2.eq_swap ▸ ey⟩⟩
  have dec : (B \ a.body).card < B.card := Finset.card_lt_card
    (Finset.sdiff_ssubset ha.sub ⟨_, a.left_mem⟩)
  obtain ⟨T,good,apart,thin⟩ := pairUp (B \ a.body) X g
  refine ⟨insert a T, ?_, ?_, ?_⟩
  · intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha
    · exact (good _ hb).mono Finset.sdiff_subset
  · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨apart, fun b hb _ ↦ Finset.disjoint_sdiff.mono_right (good b hb).sub⟩
  · have eqn : (B \ a.body) \ bodies T = B \ (a.body ∪ bodies T) := by ext; simp; tauto
    rw [eqn] at thin; simpa only [bodies, Finset.biUnion_insert] using thin
termination_by B.card

end EG.Wedge
