import Submission.CompressDefs

/-! Greedy contraction of disjoint pairs without creating loops or parallel edges.
Conflicts use fibers of the **current** map, so edges into previously contracted pairs count. -/

namespace Erdos184.Local
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V]

noncomputable def pairFiber (f : V → V) (b : V) : Finset V := univ.filter (f · = b)

/-- A singleton representative in the current contraction. -/
def PairSingle (f : V → V) (x : V) : Prop := f x = x ∧ ∀ a, f a = x → a = x

structure PairInvariant (E : Edges V) (U : Finset V) (W : I → Finset V) (f : V → V) : Prop where
  idem : ∀ x, f (f x) = f x
  maps : ∀ x ∈ U, f x ∈ U
  outside : ∀ x ∉ U, f x = x
  fibers : ∀ b, (pairFiber f b).card ≤ 2
  mates : ∀ x y, f x = f y → x ≠ y → ∃ i, x ∈ W i ∧ y ∈ W i
  no_loop : ∀ x y, s(x,y) ∈ E → f x ≠ f y
  lift_ordered : ∀ {a b c d}, s(a,b) ∈ E → s(c,d) ∈ E → f a = f c → f b = f d → a = c ∧ b = d

omit [Fintype V] in
private theorem rev_edge {E : Edges V} {x y : V} (h : s(x,y) ∈ E) : s(y,x) ∈ E :=
  Sym2.eq_swap (a := x) (b := y) ▸ h

variable {U : Finset V} {W : I → Finset V} {E : Edges V} {f : V → V} {D H : ℕ}

/-- The one-pair update; `sep` tests the neighborhoods after all earlier identifications. -/
private theorem merge_single (P : PairInvariant E U W f) (i : I) {x y : V}
    (xw : x ∈ W i) (yw : y ∈ W i) (xu : x ∈ U) (yu : y ∈ U) (xy : x ≠ y)
    (xs : PairSingle f x) (ys : PairSingle f y)
    (indep : ∀ a ∈ W i, ∀ b ∈ W i, s(a,b) ∉ E)
    (sep : ∀ a b, s(x,a) ∈ E → s(y,b) ∈ E → f a ≠ f b) :
    ∃ g : V → V, PairInvariant E U W g ∧ (U.image g).card < (U.image f).card := by
  classical
  let g (a : V) := if a = y then x else f a
  have alt {a b : V} (h : g a = g b) : f a = f b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    by_cases ha : a = y <;> by_cases hb : b = y
    · exact .inl (by rw [ha,hb])
    · have e : x = f b := by simpa [g,ha,hb] using h
      exact .inr (.inr ⟨ha, xs.2 _ e.symm⟩)
    · have e : f a = x := by simpa [g,ha,hb] using h
      exact .inr (.inl ⟨xs.2 _ e, hb⟩)
    · exact .inl (by simpa [g,ha,hb] using h)
  have across {b d : V} (eb : s(x,b) ∈ E) (ed : s(y,d) ∈ E) (h : g b = g d) : False := by
    rcases alt h with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact sep _ _ eb ed old
    · exact indep _ xw _ xw eb
    · exact indep _ xw _ yw eb
  have skip {a : V} (ha : a ≠ y) : f a ≠ y := fun e => ha (ys.2 _ e)
  have noy (a : V) : g a ≠ y := by by_cases ha : a = y <;> simp [g, ha, xy, skip]
  refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a
    by_cases ha : a = y
    · simp [g, ha, xy, xs.1]
    · simp [g, ha, skip ha, P.idem]
  · intro a ha
    by_cases h : a = y <;> simp [g, h, xu, P.maps _ ha]
  · intro a ha
    have ne : a ≠ y := fun h => ha (h ▸ yu)
    simp [g, ne, P.outside _ ha]
  · intro b
    by_cases h : b = x
    · subst b
      rw [← card_pair xy]
      apply card_le_card
      intro a ha
      have ea := (mem_filter.mp ha).2
      by_cases hy : a = y
      · simp [hy]
      · have fx : f a = x := by simpa [g, hy] using ea
        simp [xs.2 _ fx]
    · apply le_trans _ (P.fibers b)
      apply card_le_card
      intro a ha
      have ea := (mem_filter.mp ha).2
      by_cases hy : a = y
      · have : x = b := by simpa [g, hy] using ea
        exact (h this.symm).elim
      · exact mem_filter.mpr ⟨mem_univ _, by simpa [g, hy] using ea⟩
  · intro a b hab ne
    rcases alt hab with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.mates _ _ old ne
    · exact ⟨i,xw,yw⟩
    · exact ⟨i,yw,xw⟩
  · intro a b eb eq
    rcases alt eq with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.no_loop _ _ eb old
    · exact indep _ xw _ yw eb
    · exact indep _ yw _ xw eb
  · intro a b c d eb ed ac bd
    rcases alt ac with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases alt bd with old' | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact P.lift_ordered eb ed old old'
      · exact (across (rev_edge eb) (rev_edge ed) ac).elim
      · exact (across (rev_edge ed) (rev_edge eb) ac.symm).elim
    · exact (across eb ed bd).elim
    · exact (across ed eb bd.symm).elim
  · apply lt_of_le_of_lt _ (card_erase_lt_of_mem (s := U.image f) (a := y) (ys.1 ▸ mem_image_of_mem f yu))
    apply card_le_card
    refine image_subset_iff.mpr fun a ha => mem_erase.mpr ⟨noy a, ?_⟩
    by_cases h : a = y
    · simpa [g,h,xs.1] using mem_image_of_mem f xu
    · simpa [g,h] using mem_image_of_mem f ha

private theorem find_merge (P : PairInvariant E U W f) (i : I) (dom : W i ⊆ U)
    (deg : ∀ x ∈ W i, (neighbors E univ x).card ≤ D)
    (thin : ∀ z, (neighbors E (W i) z).card ≤ H)
    (indep : ∀ a ∈ W i, ∀ b ∈ W i, s(a,b) ∉ E)
    (large : 1 + D*(2*H) < ((W i).filter (PairSingle f)).card) :
    ∃ g : V → V, PairInvariant E U W g ∧ (U.image g).card < (U.image f).card := by
  classical
  let S := (W i).filter (PairSingle f)
  have sp : 0 < S.card := by change 0 < ((W i).filter (PairSingle f)).card; omega
  obtain ⟨x,hx⟩ := card_pos.mp sp
  have ⟨xw,xs⟩ := mem_filter.mp hx
  let N := neighbors E univ x
  let B (a : V) := (pairFiber f (f a)).biUnion (neighbors E (W i))
  have bsize (a : V) : (B a).card ≤ 2*H :=
    (card_biUnion_le_card_mul _ _ H fun z _ => thin z).trans (Nat.mul_le_mul_right _ (P.fibers _))
  have limit : (insert x (N.biUnion B)).card < S.card := calc
    _ ≤ (N.biUnion B).card + 1 := card_insert_le ..
    _ ≤ N.card*(2*H) + 1 := Nat.add_le_add_right (card_biUnion_le_card_mul _ _ _ fun a _ => bsize a) _
    _ ≤ D*(2*H) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (deg _ xw)) _
    _ < _ := by simpa [S, Nat.add_comm] using large
  obtain ⟨y,hy,ok⟩ := exists_mem_notMem_of_card_lt_card limit
  have ⟨yw,ys⟩ := mem_filter.mp hy
  obtain ⟨yx, ok'⟩ := not_or.mp (ok ∘ mem_insert.mpr)
  apply merge_single P i xw yw (dom xw) (dom yw) (Ne.symm yx) xs ys indep
  intro a b ex ey eq
  apply ok'
  exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ex⟩,
    mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, eq.symm⟩, mem_filter.mpr ⟨yw, rev_edge ey⟩⟩⟩

/-- Starting at the identity, recursively extend by safe merges until no class is large.
Each call strictly decreases the number of representatives in the ambient support. -/
theorem greedy_pair (hl : Loopless E) (dom : ∀ i, W i ⊆ U)
    (deg : ∀ i, ∀ x ∈ W i, (neighbors E univ x).card ≤ D)
    (thin : ∀ i z, (neighbors E (W i) z).card ≤ H)
    (indep : ∀ i, ∀ a ∈ W i, ∀ b ∈ W i, s(a,b) ∉ E) :
    ∃ f : V → V, PairInvariant E U W f ∧ ∀ i, ((W i).filter (PairSingle f)).card ≤ 1 + D*(2*H) := by
  classical
  have init : PairInvariant E U W id := by
    refine ⟨fun _ => rfl, fun _ => id, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro b
      have h : pairFiber id b = {b} := by ext a; simp [pairFiber]
      simp [h]
    · exact fun _ _ eq ne => (ne eq).elim
    · intro x y he eq
      change x = y at eq
      exact hl _ (eq ▸ he)
    · exact fun _ _ eq eq' => ⟨eq,eq'⟩
  have run (n : ℕ) (f : V → V) (hf : (U.image f).card = n) (P : PairInvariant E U W f) :
      ∃ g : V → V, PairInvariant E U W g ∧ ∀ i, ((W i).filter (PairSingle g)).card ≤ 1 + D*(2*H) := by
    induction n using Nat.strong_induction_on generalizing f with
    | h n ih =>
      by_cases stop : ∀ i, ((W i).filter (PairSingle f)).card ≤ 1 + D*(2*H)
      · exact ⟨f,P,stop⟩
      · obtain ⟨i,hi⟩ := not_forall.mp stop
        obtain ⟨g,P',lt⟩ := find_merge P i (dom i) (deg i) (thin i) (indep i) (lt_of_not_ge hi)
        exact ih _ (lt.trans_eq hf) _ rfl P'
  exact run _ id rfl init

/-- Ordered edge uniqueness gives injectivity on the original unordered edge tokens. -/
theorem PairInvariant.edge_inj (P : PairInvariant E U W f) : Set.InjOn (Sym2.map f) ↑E := by
  intro e he e' he' eq
  induction e using Sym2.inductionOn with | _ x y =>
    induction e' using Sym2.inductionOn with | _ a b =>
      rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · obtain ⟨rfl,rfl⟩ := P.lift_ordered he he' h₁ h₂
        rfl
      · obtain ⟨rfl,rfl⟩ := P.lift_ordered he (rev_edge he') h₁ h₂
        exact Sym2.eq_swap

theorem PairInvariant.image_loopless (P : PairInvariant E U W f) : Loopless (E.image (Sym2.map f)) := by
  intro z hz
  obtain ⟨e, he, eq⟩ := mem_image.mp hz
  induction e using Sym2.inductionOn with | _ a b =>
    rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> exact P.no_loop _ _ he (h₁.trans h₂.symm)

omit [Fintype V] in
theorem pair_supported_image (f : V → V) (hs : Supported E U) :
    Supported (E.image (Sym2.map f)) (U.image f) := by
  intro x y h
  obtain ⟨e, he, eq⟩ := mem_image.mp h
  induction e using Sym2.inductionOn with | _ a b =>
    obtain ⟨ha,hb⟩ := hs a b he
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩
    · exact ⟨mem_image_of_mem _ hb,mem_image_of_mem _ ha⟩

theorem PairInvariant.unique_owner (P : PairInvariant E U W f)
    (ds : Pairwise fun i j => Disjoint (W i) (W j)) {x y : V} (h : f x = f y) (ne : x ≠ y) :
    ∃! i, x ∈ W i ∧ y ∈ W i := by
  obtain ⟨i,hi⟩ := P.mates _ _ h ne
  exact ⟨i, hi, fun j hj => by_contra fun e => disjoint_left.mp (ds e) hj.1 hi.1⟩

theorem PairInvariant.half (P : PairInvariant E U W f) : U.card ≤ 2*(U.image f).card := by
  refine card_le_mul_card_image _ _ fun b _ => le_trans (card_le_card ?_) (P.fibers b)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

variable [Fintype I]

/-- Every nonsingle original in the owner union either disappears from the ambient image,
or is the representative of an original that disappears. -/
theorem PairInvariant.count (P : PairInvariant E U W f) (dom : ∀ i, W i ⊆ U) {k : ℕ}
    (few : ∀ i, ((W i).filter (PairSingle f)).card ≤ k) :
    (univ.biUnion W).card ≤ Fintype.card I * k + 2*(U.card - (U.image f).card) := by
  classical
  let M := U \ U.image f
  let S (i : I) := (W i).filter (PairSingle f)
  have moved {x : V} (hx : x ∈ U) (ne : f x ≠ x) : x ∈ M := by
    apply mem_sdiff.mpr ⟨hx, ?_⟩
    intro hx'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx'
    exact ne (P.idem _)
  have inc : univ.biUnion W ⊆ univ.biUnion S ∪ (M ∪ M.image f) := by
    intro x hx
    obtain ⟨i,_,xw⟩ := mem_biUnion.mp hx
    by_cases sing : PairSingle f x
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨xw,sing⟩⟩)
    apply mem_union_right
    by_cases fx : f x = x
    · have ex : ¬ ∀ a, f a = x → a = x := fun h => sing ⟨fx,h⟩
      push Not at ex
      obtain ⟨a,fa,ax⟩ := ex
      have ne : f a ≠ a := fun eq => ax (eq.symm.trans fa)
      have au : a ∈ U := by_contra fun ha => ne (P.outside _ ha)
      exact mem_union_right _ (mem_image.mpr ⟨a,moved au ne,fa⟩)
    · exact mem_union_left _ (moved (dom _ xw) fx)
  have cm : M.card = U.card - (U.image f).card := card_sdiff_of_subset (image_subset_iff.mpr P.maps)
  calc
    _ ≤ _ := card_le_card inc
    _ ≤ (univ.biUnion S).card + (M ∪ M.image f).card := card_union_le ..
    _ ≤ univ.card * k + (M.card + (M.image f).card) :=
      Nat.add_le_add (card_biUnion_le_card_mul _ _ _ fun i _ => few i) (card_union_le ..)
    _ ≤ Fintype.card I * k + (M.card + M.card) := by
      simpa only [card_univ] using Nat.add_le_add_left (Nat.add_le_add_left
        (card_image_le (f := f) (s := M)) M.card) (Fintype.card I * k)
    _ = _ := by rw [cm]; omega

end Erdos184.Local
