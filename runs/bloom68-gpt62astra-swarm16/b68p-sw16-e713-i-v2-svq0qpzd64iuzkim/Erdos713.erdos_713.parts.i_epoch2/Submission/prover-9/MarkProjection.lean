import Submission.MarkTemplate

/-! Projection of copies in bounded blowups of graphs with no rectangles. -/

namespace Erdos713.Mark
open SimpleGraph Function Finset
variable {U I V : Type*} {d : ℕ} {ends : I → Bool → U} {G : SimpleGraph V}

/-- In a rectangle one of the pairs of opposite vertices agrees. -/
def UniqueJoin (G : SimpleGraph V) : Prop := ∀ {a b x y : V}, G.Adj a x → G.Adj a y →
  G.Adj b x → G.Adj b y → a = b ∨ x = y

/-- Independent `d`-fold blowup. -/
abbrev cloned (d : ℕ) (G : SimpleGraph V) : SimpleGraph (V × Fin d) := G.comap Prod.fst

namespace Projection
variable (f : (H ends d).Copy (cloned d G))

abbrev proj (p : Vertex U I d) : V := (f p).1

lemma adj {x y : Vertex U I d} (e : Arc ends d x y) : G.Adj (proj f x) (proj f y) :=
  f.toHom.map_adj e.adj

/-- A projection fiber has at most `d` distinct marked labels. -/
lemma fiber_bound (s : Finset (Vertex U I d)) (v : V) (hs : ∀ p ∈ s, proj f p = v) :
    s.card ≤ d := by
  have hi : Set.InjOn (fun p ↦ (f p).2) ↑s := by
    intro x hx y hy hh
    exact f.injective (Prod.ext ((hs _ hx).trans (hs _ hy).symm) hh)
  simpa only [card_univ, Fintype.card_fin] using
    (card_le_card_of_injOn (t := univ) _ (fun _ _ ↦ mem_univ _) hi)

lemma two_fiber_bound (s : Finset (Vertex U I d)) (v w : V)
    (hs : ∀ p ∈ s, proj f p = v ∨ proj f p = w) : s.card ≤ 2 * d := by
  classical
  have ha := fiber_bound f (s.filter fun p ↦ proj f p = v) v (fun p hp ↦ (mem_filter.mp hp).2)
  have hb := fiber_bound f (s.filter fun p ↦ ¬ proj f p = v) w
    (fun p hp ↦ (hs _ (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2)
  have hh := card_filter_add_card_filter_not (s := s) (fun p ↦ proj f p = v)
  omega

/-- The selected side of a square which charges one slot in the two center fibers. -/
noncomputable def side (c : Center U I) (j : Fin (pages d c)) : Bool := by
  classical
  exact if proj f (.inr ⟨c,j,false⟩) = proj f (.inl c.tip) then false else true

noncomputable def pay (c : Center U I) : Fin (pages d c) ↪ Vertex U I d where
  toFun j := Sum.inr ⟨c,j,side f c j⟩
  inj' j j' h := (show j = j' ∧ side f c j = side f c j' by simpa using h).1

noncomputable def cost (c : Center U I) := (univ : Finset (Fin (pages d c))).map (pay f c)

@[simp] lemma card_cost (c : Center U I) : (cost f c).card = pages d c := by simp [cost]

lemma cost_notCore (c : Center U I) (a : Core U I) : Sum.inl a ∉ cost f c := by
  intro h
  obtain ⟨_,_,hhh⟩ := mem_map.mp h
  simp [pay] at hhh

lemma cost_disjoint {a b : Center U I} (hab : a ≠ b) : Disjoint (cost f a) (cost f b) := by
  refine disjoint_left.mpr ?_
  rintro p ha hb
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  obtain ⟨j,_,h⟩ := mem_map.mp hb
  apply hab
  exact (congrArg Sigma.fst (Sum.inr.inj h)).symm

variable (hr : UniqueJoin G)
include hr

lemma cost_class (c : Center U I) (p) (hp : p ∈ cost f c) :
    proj f p = proj f (.inl c.root) ∨ proj f p = proj f (.inl c.tip) := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp hp
  let x : Vertex U I d := .inr ⟨c,j,false⟩
  let y : Vertex U I d := .inr ⟨c,j,true⟩
  have h := hr (adj f (.mark c)) (adj f (.rootPage c j))
    (adj f (.tipPage c j)) (adj f (.page c j)).symm
  by_cases he : proj f x = proj f (Sum.inl c.tip)
  · right
    simp only [x] at he
    simp [pay,side,he]
  · left
    have he' := (h.resolve_right (Ne.symm he)).symm
    simp only [pay,Embedding.coeFn_mk,side]
    simp only [x] at he
    rw [if_neg he]
    exact he'

lemma wit_sep (i : I) (s : Bool) :
    proj f (.inl (.wit i s false)) ≠ proj f (.inl (.wit i s true)) := by
  classical
  intro he
  let c₀ : Center U I := .binary i s false
  let c₁ : Center U I := .binary i s true
  let a : Vertex U I d := .inl (.anchor i s)
  let b : Vertex U I d := .inl (.wit i s false)
  let B := cost f c₀ ∪ cost f c₁
  have hc : c₀ ≠ c₁ := by simp [c₀,c₁]
  have hsize : B.card = 2*d := by
    simp [B, card_union_of_disjoint (cost_disjoint f hc),c₀,c₁,pages,two_mul]
  have ha : a ∉ B := by simp [a,B,cost_notCore]
  have hbound := two_fiber_bound f (insert a B) (proj f a) (proj f b) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Or.inl rfl
    · rcases mem_union.mp hp with h0|h1
      · exact cost_class f hr c₀ p h0
      · rcases cost_class f hr c₁ p h1 with h|h
        · exact Or.inl h
        · exact Or.inr (h.trans he.symm))
  rw [card_insert_of_notMem ha,hsize] at hbound
  omega

lemma anchor_eq (i : I) (s : Bool) :
    proj f (.inl (.anchor i s)) = proj f (.inl (.head (ends i s))) :=
  (hr (adj f (.mark (.binary i s false))) (adj f (.mark (.binary i s true)))
    (adj f (.inc i s false)) (adj f (.inc i s true))).resolve_right (wit_sep f hr i s)

omit hr in
open scoped Classical in
noncomputable def onHead (v : U) :=
  (cost f (.unary v)).filter (fun p ↦ proj f p = proj f (.inl (.head v)))

lemma card_onHead (v : U) : d / 2 + 1 ≤ (onHead f v).card := by
  classical
  let c : Center U I := .unary v
  have hbound := fiber_bound f ((cost f c).filter fun p ↦ ¬proj f p = proj f (.inl (.head v)))
    (proj f (.inl c.tip)) (by
      intro p hp
      exact (cost_class f hr c p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2)
  have hsum := card_filter_add_card_filter_not (s := cost f c)
    (fun p ↦ proj f p = proj f (.inl (.head v)))
  change (onHead f v).card + _ = _ at hsum
  rw [card_cost] at hsum
  change _ = d + d / 2 + 1 at hsum
  omega

lemma head_injective : Injective (fun v : U ↦ proj f (.inl (.head v))) := by
  classical
  intro v w h
  by_contra hn
  have hd : Disjoint (onHead f v) (onHead f w) := by
    have hh : (Center.unary v : Center U I) ≠ .unary w := by simpa using hn
    exact (cost_disjoint f hh).mono (filter_subset ..) (filter_subset ..)
  have hbound := fiber_bound f (onHead f v ∪ onHead f w) _ (by
    intro p hp
    rcases mem_union.mp hp with hv|hw
    · exact (mem_filter.mp hv).2
    · exact (mem_filter.mp hw).2.trans h.symm)
  rw [card_union_of_disjoint hd] at hbound
  have := card_onHead f hr v
  have := card_onHead f hr w
  omega

/-- Every copy in the independent blowup determines a genuine copy of the base incidence graph. -/
def decode : (base ends).Copy G := by
  let g (v : U) := proj f (.inl (.head v))
  have hadj (i : I) : G.Adj (g (ends i false)) (g (ends i true)) := by
    dsimp [g]
    rw [← anchor_eq f hr i false, ← anchor_eq f hr i true]
    exact adj f (.matching i)
  refine ⟨⟨g, ?_⟩, head_injective f hr⟩
  intro x y h
  rcases h.2 with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact hadj i
  · exact (hadj i).symm

end Projection

lemma free_cloned (hr : UniqueJoin G) (hF : (base ends).Free G) :
    (H ends d).Free (cloned d G) := fun ⟨f⟩ ↦ hF ⟨Projection.decode f hr⟩

end Erdos713.Mark

#print axioms Erdos713.Mark.free_cloned
