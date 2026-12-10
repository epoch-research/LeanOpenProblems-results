import FormalConjecturesUtil

/-!
# Linear number of empty octants in three dimensions

A canonical maximal empty octant has at most three blocking points. The later of its
first two finite blockers in the third-coordinate sweep determines the whole octant.
The proof counts the resulting certificates directly rather than maintaining the sweep.
-/

namespace Erdos104.OctantCaps
open Finset

abbrev V := WithTop ℤ
abbrev Box := V × V × V

structure Chart (I : Type*) where
  x : I → V
  y : I → V
  z : I → V

namespace Chart
variable {I : Type*} (c : Chart I)

def hit (q : Box) (i : I) : Prop := c.x i < q.1 ∧ c.y i < q.2.1 ∧ c.z i < q.2.2

def clear (S : Finset I) (q : Box) : Prop := ∀ i ∈ S, ¬c.hit q i

def xblock (q : Box) (i : I) : Prop := c.x i=q.1 ∧ c.y i<q.2.1 ∧ c.z i<q.2.2

def yblock (q : Box) (i : I) : Prop := c.x i<q.1 ∧ c.y i=q.2.1 ∧ c.z i<q.2.2

def zblock (q : Box) (i : I) : Prop := c.x i<q.1 ∧ c.y i<q.2.1 ∧ c.z i=q.2.2

/-- Every non-infinite facet has a blocker in its relative interior. -/
structure Valid (S : Finset I) (q : Box) : Prop where
  empty : c.clear S q
  west : q.1=⊤ ∨ ∃ i∈S, c.xblock q i
  south : q.2.1=⊤ ∨ ∃ i∈S, c.yblock q i
  low : q.2.2=⊤ ∨ ∃ i∈S, c.zblock q i

private theorem eq_of_xy {S : Finset I} {q q' : Box} (h : c.Valid S q) (h' : c.Valid S q')
    (ex : q.1=q'.1) (ey : q.2.1=q'.2.1) : q=q' := by
  have fin (a b : Box) (ha : c.Valid S a) (hb : c.Valid S b)
      (eax : a.1=b.1) (eay : a.2.1=b.2.1) : b.2.2 ≤ a.2.2 := by
    rcases ha.low with H|⟨i,hi,hq⟩
    · simp [H]
    · by_contra! hl
      exact hb.empty i hi ⟨eax ▸ hq.1, eay ▸ hq.2.1, hq.2.2 ▸ hl⟩
  exact Prod.ext ex <| Prod.ext ey <| le_antisymm (fin _ _ h' h ex.symm ey.symm) (fin _ _ h h' ex ey)

private def leftKey (S : Finset I) (q : Box) (i : I) : Prop :=
  i∈S ∧ c.xblock q i ∧ (q.2.1=⊤ ∨ ∃ j∈S, c.yblock q j ∧ c.z j≤c.z i)

private def rightKey (S : Finset I) (q : Box) (i : I) : Prop :=
  i∈S ∧ c.yblock q i ∧ (q.1=⊤ ∨ ∃ j∈S, c.xblock q j ∧ c.z j≤c.z i)

private theorem left_unique {S : Finset I} {q q' : Box} {i : I}
    (h : c.Valid S q) (h' : c.Valid S q') (k : c.leftKey S q i) (k' : c.leftKey S q' i) : q=q' := by
  have ex : q.1 = q'.1 := k.2.1.1.symm.trans k'.2.1.1
  have aux (a b : Box) (ka : c.leftKey S a i) (kb : c.leftKey S b i) (hb : c.Valid S b)
      (ef : a.1=b.1) : b.2.1 ≤ a.2.1 := by
    rcases ka.2.2 with H|⟨j,hj,hs,hz⟩
    · simp [H]
    · by_contra! hh
      exact hb.empty j hj ⟨ef ▸ hs.1, hs.2.1 ▸ hh, hz.trans_lt kb.2.1.2.2⟩
  exact c.eq_of_xy h h' ex (le_antisymm (aux _ _ k' k h ex.symm) (aux _ _ k k' h' ex))

private theorem right_unique {S : Finset I} {q q' : Box} {i : I}
    (h : c.Valid S q) (h' : c.Valid S q') (k : c.rightKey S q i) (k' : c.rightKey S q' i) : q=q' := by
  have ey : q.2.1 = q'.2.1 := k.2.1.2.1.symm.trans k'.2.1.2.1
  have aux (a b : Box) (ka : c.rightKey S a i) (kb : c.rightKey S b i) (hb : c.Valid S b)
      (ef : a.2.1=b.2.1) : b.1 ≤ a.1 := by
    rcases ka.2.2 with H|⟨j,hj,hs,hz⟩
    · simp [H]
    · by_contra! hh
      exact hb.empty j hj ⟨hs.1 ▸ hh, ef ▸ hs.2.1, hz.trans_lt kb.2.1.2.2⟩
  exact c.eq_of_xy h h' (le_antisymm (aux _ _ k' k h ey.symm) (aux _ _ k k' h' ey)) ey

private def hasKey (S : Finset I) (q : Box) : Option (Bool × I) → Prop
  | none => q.1=⊤ ∧ q.2.1=⊤
  | some (false,i) => c.leftKey S q i
  | some (true,i) => c.rightKey S q i

private def keys [DecidableEq I] (S : Finset I) : Finset (Option (Bool × I)) :=
  insert none (((univ : Finset Bool) ×ˢ S).image some)

private theorem key_exists {S : Finset I} [DecidableEq I] {q : Box} (h : c.Valid S q) :
    ∃ k∈keys S, c.hasKey S q k := by
  by_cases ex : q.1=⊤
  · by_cases ey : q.2.1=⊤
    · exact ⟨none, by simp [keys], ex, ey⟩
    · obtain ⟨i,hi,hs⟩ := h.south.resolve_left ey
      exact ⟨some (true,i),by simp [keys,hi],hi,hs,Or.inl ex⟩
  · obtain ⟨i,hi,hx⟩ := h.west.resolve_left ex
    rcases h.south with ey|⟨j,hj,hy⟩
    · exact ⟨some (false,i),by simp [keys,hi],hi,hx,Or.inl ey⟩
    · rcases le_total (c.z j) (c.z i) with hz|hz
      · exact ⟨some (false,i),by simp [keys,hi],hi,hx,Or.inr ⟨j,hj,hy,hz⟩⟩
      · exact ⟨some (true,j),by simp [keys,hj],hj,hy,Or.inr ⟨i,hi,hx,hz⟩⟩

private theorem key_unique {S : Finset I} {q q' : Box} (h : c.Valid S q) (h' : c.Valid S q')
    {k : Option (Bool × I)} (hk : c.hasKey S q k) (hk' : c.hasKey S q' k) : q=q' := by
  rcases k with _|⟨b,i⟩
  · exact c.eq_of_xy h h' (hk.1.trans hk'.1.symm) (hk.2.trans hk'.2.symm)
  · cases b
    · exact c.left_unique h h' hk hk'
    · exact c.right_unique h h' hk hk'

/-- A three-dimensional sample of size `s` has at most `2s+1` blocked empty
orthants, including all infinite boundary cases. Ranks need not be distinct. -/
theorem card_le (S : Finset I) (L : Finset Box) (h : ∀ q∈L, c.Valid S q) : L.card ≤ 2*S.card + 1 := by
  classical
  let F (k : Option (Bool × I)) := L.filter (fun q => c.hasKey S q k)
  have hk : ∀ k, (F k).card ≤ 1 := by
    intro k
    exact card_le_one.mpr fun q hq q' hq' => c.key_unique (h q (mem_filter.mp hq).1)
      (h q' (mem_filter.mp hq').1) (mem_filter.mp hq).2 (mem_filter.mp hq').2
  calc
    L.card ≤ ((keys S).biUnion F).card := by
      apply card_le_card
      intro q hq
      obtain ⟨k,hk,hqk⟩ := c.key_exists (h q hq)
      exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hq,hqk⟩⟩
    _ ≤ ∑ k∈keys S, (F k).card := card_biUnion_le
    _ ≤ ∑ _k∈keys S, 1 := sum_le_sum (fun k _ => hk k)
    _ ≤ _ := by simp [keys,card_image_of_injective _ (Option.some_injective _)]


private theorem cut_block (T : Finset I) (f : I → V) :
    T.inf f=⊤ ∨ ∃i ∈ T, f i = T.inf f := by
  rcases T.eq_empty_or_nonempty with h | h
  · simp [h]
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_inf T h f
    exact Or.inr ⟨i,hi,he.symm⟩

/-- A query with empty interior over the sample is contained in a blocked empty
octant. Each of the three facets is pushed in turn to its first obstruction. -/
theorem cover (S : Finset I) {q : Box} (h : c.clear S q) :
    ∃ p : Box, q ≤ p ∧ c.Valid S p := by
  classical
  let X := S.filter fun i => c.y i < q.2.1 ∧ c.z i < q.2.2
  let x := X.inf c.x
  have hx : q.1 ≤ x := Finset.le_inf fun i hi => le_of_not_gt fun hxi =>
    h i (mem_filter.mp hi).1 ⟨hxi,(mem_filter.mp hi).2⟩
  let Y := S.filter fun i => c.x i < x ∧ c.z i < q.2.2
  let y := Y.inf c.y
  have hy : q.2.1 ≤ y := by
    apply Finset.le_inf; intro i hi
    obtain ⟨his,hix,hiz⟩ := mem_filter.mp hi
    apply le_of_not_gt; intro hiy
    exact hix.not_ge (inf_le (mem_filter.mpr ⟨his,hiy,hiz⟩ : i ∈ X))
  let Z := S.filter fun i => c.x i<x ∧ c.y i<y
  let z := Z.inf c.z
  have hz : q.2.2 ≤ z := by
    apply Finset.le_inf; intro i hi
    obtain ⟨his,hix,hiy⟩ := mem_filter.mp hi
    apply le_of_not_gt; intro hiz
    exact hiy.not_ge (inf_le (mem_filter.mpr ⟨his,hix,hiz⟩ : i ∈ Y))
  refine ⟨(x,y,z),⟨hx,hy,hz⟩,?_,?_,?_,?_⟩
  · rintro i hi ⟨hix,hiy,hiz⟩
    exact hiz.not_ge (inf_le (mem_filter.mpr ⟨hi,hix,hiy⟩ : i ∈ Z))
  · rcases cut_block X c.x with h|⟨i,hi,he⟩
    · exact Or.inl h
    obtain ⟨his,hiy,hiz⟩ := mem_filter.mp hi
    exact Or.inr ⟨i,his,he,hiy.trans_le hy,hiz.trans_le hz⟩
  · rcases cut_block Y c.y with h|⟨i,hi,he⟩
    · exact Or.inl h
    obtain ⟨his,hix,hiz⟩ := mem_filter.mp hi
    exact Or.inr ⟨i,his,hix,he,hiz.trans_le hz⟩
  · rcases cut_block Z c.z with h|⟨i,hi,he⟩
    · exact Or.inl h
    obtain ⟨his,hix,hiy⟩ := mem_filter.mp hi
    exact Or.inr ⟨i,his,hix,hiy,he⟩

/-- Testable list of potential boxes in an ambient point set (the interior need not be empty). -/
structure Supported (U : Finset I) (q : Box) : Prop where
  west : q.1=⊤ ∨ ∃ i∈U, c.xblock q i
  south : q.2.1=⊤ ∨ ∃ i∈U, c.yblock q i
  low : q.2.2=⊤ ∨ ∃ i∈U, c.zblock q i

noncomputable def xdefs (U : Finset I) (q : Box) : Finset I :=
  by classical exact U.filter (fun i => q.1≠⊤ ∧ c.xblock q i)

noncomputable def ydefs (U : Finset I) (q : Box) : Finset I :=
  by classical exact U.filter (fun i => q.2.1≠⊤ ∧ c.yblock q i)

noncomputable def zdefs (U : Finset I) (q : Box) : Finset I :=
  by classical exact U.filter (fun i => q.2.2≠⊤ ∧ c.zblock q i)

noncomputable def definers (U : Finset I) (q : Box) : Finset I :=
  by classical exact c.xdefs U q ∪ c.ydefs U q ∪ c.zdefs U q

noncomputable def conflict (U : Finset I) (q : Box) : Finset I :=
  by classical exact U.filter (c.hit q)

theorem disjoint_lists (U : Finset I) (q : Box) : Disjoint (c.definers U q) (c.conflict U q) := by
  classical
  rw [Finset.disjoint_left]; intro i hi hi'
  obtain ⟨_,hinh⟩ := mem_filter.mp hi'
  simp only [definers,mem_union,xdefs,ydefs,zdefs,mem_filter] at hi
  rcases hi with (⟨_,_,h⟩|⟨_,_,h⟩)|⟨_,_,h⟩
  · exact hinh.1.ne h.1
  · exact hinh.2.1.ne h.2.1
  · exact hinh.2.2.ne h.2.2

/-- With tied coordinates broken by an injected per-axis rank, each cap has at most
three defining sample objects. -/
theorem card_definers (U : Finset I) (q : Box) (hx : Set.InjOn c.x U) (hy : Set.InjOn c.y U)
    (hz : Set.InjOn c.z U) : (c.definers U q).card ≤ 3 := by
  classical
  have Hx : (c.xdefs U q).card≤1 := card_le_one.mpr fun i hi j hj =>
    hx (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.2.1.trans (mem_filter.mp hj).2.2.1.symm)
  have Hy : (c.ydefs U q).card≤1 := card_le_one.mpr fun i hi j hj =>
    hy (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.2.2.1.trans (mem_filter.mp hj).2.2.2.1.symm)
  have Hz : (c.zdefs U q).card≤1 := card_le_one.mpr fun i hi j hj =>
    hz (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.2.2.2.trans (mem_filter.mp hj).2.2.2.2.symm)
  unfold definers
  have h₁ := card_union_le (c.xdefs U q) (c.ydefs U q)
  have h₂ := card_union_le (c.xdefs U q ∪ c.ydefs U q) (c.zdefs U q)
  omega

/-- A supported cap appears exactly on the cylinder defined by its at most three
blockers and the forbidden interior. -/
theorem valid_iff_present {U S : Finset I} (hS : S ⊆ U) (q : Box) (h : c.Supported U q)
    (hx : Set.InjOn c.x U) (hy : Set.InjOn c.y U) (hz : Set.InjOn c.z U) :
    c.Valid S q ↔ (c.definers U q ⊆ S ∧ Disjoint S (c.conflict U q)) := by
  classical
  constructor
  · intro hv
    refine ⟨?_,Finset.disjoint_left.mpr (fun {_} hi H => hv.empty _ hi (mem_filter.mp H).2)⟩
    intro i hi
    simp only [definers,mem_union,xdefs,ydefs,zdefs,mem_filter] at hi
    rcases hi with (⟨hiU,hn,hb⟩|⟨hiU,hn,hb⟩)|⟨hiU,hn,hb⟩
    · obtain ⟨j,hj,hj'⟩ := hv.west.resolve_left hn
      rwa [hx hiU (hS hj) (hb.1.trans hj'.1.symm)]
    · obtain ⟨j,hj,hj'⟩ := hv.south.resolve_left hn
      rwa [hy hiU (hS hj) (hb.2.1.trans hj'.2.1.symm)]
    · obtain ⟨j,hj,hj'⟩ := hv.low.resolve_left hn
      rwa [hz hiU (hS hj) (hb.2.2.trans hj'.2.2.symm)]
  · rintro ⟨hD,hL⟩
    refine ⟨fun i hi H => Finset.disjoint_left.mp hL hi (mem_filter.mpr ⟨hS hi,H⟩),?_,?_,?_⟩
    · by_cases hn : q.1=⊤
      · exact Or.inl hn
      obtain ⟨i,hi,hb⟩ := h.west.resolve_left hn
      exact Or.inr ⟨i,hD (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,hn,hb⟩))),hb⟩
    · by_cases hn : q.2.1=⊤
      · exact Or.inl hn
      obtain ⟨i,hi,hb⟩ := h.south.resolve_left hn
      exact Or.inr ⟨i,hD (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hn,hb⟩))),hb⟩
    · by_cases hn : q.2.2=⊤
      · exact Or.inl hn
      obtain ⟨i,hi,hb⟩ := h.low.resolve_left hn
      exact Or.inr ⟨i,hD (mem_union_right _ (mem_filter.mpr ⟨hi,hn,hb⟩)),hb⟩


/-- Ambient list used for all samples. -/
noncomputable def catalogue (U : Finset I) : Finset Box := by
  classical
  exact ((insert ⊤ (U.image c.x)) ×ˢ ((insert ⊤ (U.image c.y)) ×ˢ (insert ⊤ (U.image c.z)))).filter (c.Supported U)

@[simp] theorem mem_catalogue {U : Finset I} {q : Box} : q∈c.catalogue U ↔ c.Supported U q := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩,h⟩
    · rcases h.west with e|⟨i,hi,hx⟩
      · simp [e]
      · exact mem_insert_of_mem (mem_image.mpr ⟨i,hi,hx.1⟩)
    · rcases h.south with e|⟨i,hi,hy⟩
      · simp [e]
      · exact mem_insert_of_mem (mem_image.mpr ⟨i,hi,hy.2.1⟩)
    · rcases h.low with e|⟨i,hi,hz⟩
      · simp [e]
      · exact mem_insert_of_mem (mem_image.mpr ⟨i,hi,hz.2.2⟩)

noncomputable def present (U S : Finset I) : Finset Box := by
  classical
  exact (c.catalogue U).filter (fun q => c.definers U q ⊆ S ∧ Disjoint S (c.conflict U q))

/-- Count bound in the defining-set / conflict-list language of double sampling. -/
theorem present_card {U S : Finset I} (hS : S⊆U) (hx : Set.InjOn c.x U) (hy : Set.InjOn c.y U)
    (hz : Set.InjOn c.z U) : (c.present U S).card ≤ 2*S.card+1 := by
  classical
  apply c.card_le
  intro q hq
  obtain ⟨H,H'⟩ := mem_filter.mp hq
  exact (c.valid_iff_present hS q (c.mem_catalogue.mp H) hx hy hz).mpr H'

/-- Every sample-empty orthant is dominated by a canonical box actually present. -/
theorem present_cover {U S : Finset I} (hS : S⊆U) (hx : Set.InjOn c.x U) (hy : Set.InjOn c.y U)
    (hz : Set.InjOn c.z U) {q : Box} (he : c.clear S q) : ∃ p∈c.present U S, q≤p := by
  classical
  obtain ⟨p,hp,hs⟩ := c.cover S he
  have back : c.Supported U p := by
    constructor
    · rcases hs.west with H|⟨i,hi,H⟩
      · exact Or.inl H
      · exact Or.inr ⟨i,hS hi,H⟩
    · rcases hs.south with H|⟨i,hi,H⟩
      · exact Or.inl H
      · exact Or.inr ⟨i,hS hi,H⟩
    · rcases hs.low with H|⟨i,hi,H⟩
      · exact Or.inl H
      · exact Or.inr ⟨i,hS hi,H⟩
  exact ⟨p,mem_filter.mpr ⟨c.mem_catalogue.mpr back, (c.valid_iff_present hS p back hx hy hz).mp hs⟩,hp⟩

end Chart
end Erdos104.OctantCaps
