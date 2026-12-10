import Submission.WedgeBasic

/-! A vertex-disjoint chunk, with unused spokes at both ends of every link,
closes to one simple cycle. Its reserve load is witnessed by its body load. -/
namespace EG.Wedge
open SimpleGraph Thin

/-- `A` here is the reserve net of the edges spent by older chunks. -/
def CanLink (A : ES) (g Z : VS) (D : ℕ) : Prop :=
  ∀ x ∈ g, ∀ y ∈ g, x ≠ y → ∀ P : VS, P.card ≤ 4*(D+1) →
    ∃ z ∈ Z, z ∉ P ∧ s(x,z) ∈ A ∧ s(y,z) ∈ A

lemma canLink {R F : ES} {g Z : VS} {D : ℕ} (cap : ∀ x ∈ g, deg F x ≤ D)
    (common : ∀ x ∈ g, ∀ y ∈ g, x ≠ y → 10*(D+1) ≤ (Lift.common R Z x y).card) :
    CanLink (R \ F) g Z D := by
  intro x hx y hy ne P hP
  let K (t : ℕ) := Z.filter fun z ↦ s(t,z) ∈ F
  have hk (t) (ht : t ∈ g) : (K t).card ≤ D := (Lift.blocked_le ..).trans (cap t ht)
  have hbad : (K x ∪ K y ∪ P).card < (Lift.common R Z x y).card := by
    have := Finset.card_union_le (K x) (K y); have := Finset.card_union_le (K x ∪ K y) P
    have := common x hx y hy ne; have := hk x hx; have := hk y hy; omega
  obtain ⟨z,hz,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  obtain ⟨hz,hx,hy⟩ := Finset.mem_filter.mp hz
  simp only [K, Finset.mem_union, Finset.mem_filter, hz, true_and, not_or] at fresh
  exact ⟨z, hz, fresh.2, Finset.mem_sdiff.mpr ⟨hx, fresh.1.1⟩, Finset.mem_sdiff.mpr ⟨hy, fresh.1.2⟩⟩

private lemma twoStep {x w y : ℕ} (xw : x ≠ w) (yw : y ≠ w) (xy : x ≠ y) :
    ∃ p : Full.Walk x y, p.IsPath ∧ p.length = 2 ∧ vs p = {x,w,y} ∧ es p = {s(x,w),s(y,w)} := by
  let p : Full.Walk x y := .cons xw (.cons yw.symm .nil)
  refine ⟨p, ?_, rfl, ?_, ?_⟩
  · simp [p, xw, yw.symm, xy]
  · simp [p, vs]
  · simp [p, es, Sym2.eq_swap (a := w) (b := y)]

private structure LinkPath (A : ES) (Z P : VS) (x y : ℕ) where
  z : ℕ
  middle : z ∈ Z
  fresh : z ∉ P
  p : Full.Walk x y
  simple : p.IsPath
  len : p.length = 2
  sup : vs p = {x,z,y}
  sub : es p ⊆ A
  spokes : Spokes {x,y} Z (es p)

private lemma makeLink {A : ES} {g Z P : VS} {D x y : ℕ} (link : CanLink A g Z D)
    (offZ : Disjoint g Z) (hx : x ∈ g) (hy : y ∈ g) (ne : x ≠ y) (hP : P.card ≤ 4*(D+1)) :
    Nonempty (LinkPath A Z P x y) := by
  obtain ⟨z,hz,fresh,ex,ey⟩ := link x hx y hy ne P hP
  have h (t) (ht : t ∈ g) : t ≠ z := fun eq ↦ Finset.disjoint_left.mp offZ ht (eq ▸ hz)
  obtain ⟨q,hq,hl,vsq,esq⟩ := twoStep (h _ hx) (h _ hy) ne
  refine ⟨⟨z,hz,fresh,q,hq,hl,vsq,?_,?_⟩⟩
  · rw [esq]; simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ex ey
  · rw [esq]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨x,by simp,z,hz,rfl⟩
    · exact ⟨y,by simp,z,hz,rfl⟩

/-- An open chunk, including all internal links but not its closing link. -/
private structure Chain (T : Finset Fork) (A : ES) (g Z : VS) where
  a : ℕ
  b : ℕ
  start : a ∈ g ∩ sites T
  stop : b ∈ g ∩ sites T
  p : Full.Walk a b
  simple : p.IsPath
  long : 1 < p.length
  len : p.length + 2 = 4*T.card
  sup : vs p ⊆ sites T ∪ Z
  U : ES
  sub : U ⊆ A
  spokes : Spokes (g ∩ sites T) Z U
  edges : es p = bodies T ∪ U

private lemma Chain.small {T : Finset Fork} {A : ES} {g Z : VS} {D : ℕ} (d : Chain T A g Z)
    (small : T.card ≤ D+1) : (vs d.p).card ≤ 4*(D+1) := by
  have := List.toFinset_card_le d.p.support
  rw [Walk.length_support] at this; have := d.len; change d.p.support.toFinset.card ≤ _; omega

private lemma wedgePath {B : ES} {X g : VS} {t : Fork} (hg : g ⊆ X) (gt : t.Good B X g) :
    ∃ p : Full.Walk t.x t.y, p.IsPath ∧ p.length = 2 ∧ vs p = t.sites ∧ es p = t.body :=
  twoStep (fun eq ↦ gt.outside (eq ▸ hg gt.left)) (fun eq ↦ gt.outside (eq ▸ hg gt.right)) gt.ne

private lemma single {B A : ES} {g X Z : VS} {t : Fork} (hg : g ⊆ X) (gt : t.Good B X g) :
    Nonempty (Chain {t} A g Z) := by
  obtain ⟨p,hp,len,sup,edges⟩ := wedgePath hg gt
  refine ⟨⟨t.x,t.y,?_,?_,p,hp,by omega,by simp [len],?_,∅, by simp, by simp [Spokes],?_⟩⟩
  · exact Finset.mem_inter.mpr ⟨gt.left,by simp [sites, Fork.sites]⟩
  · exact Finset.mem_inter.mpr ⟨gt.right,by simp [sites, Fork.sites]⟩
  · simp [sup, sites]
  · simpa [bodies] using edges

private lemma extend {T : Finset Fork} {B A : ES} {X g Z : VS} {D : ℕ} {t : Fork}
    (hg : g ⊆ X) (offZ : Disjoint g Z) (clear : Disjoint (verts B) Z) (link : CanLink A g Z D)
    (d : Chain T A g Z) (gt : t.Good B X g) (fresh : t ∉ T) (small : T.card ≤ D+1)
    (apart : Disjoint t.sites (sites T)) : Nonempty (Chain (insert t T) A g Z) := by
  obtain ⟨r,hr,rl,rs,re⟩ := wedgePath hg gt
  have tz : Disjoint t.sites Z := clear.mono_left (by rw [← Fork.verts_body]; exact verts_mono gt.sub)
  have off : Disjoint t.sites (vs d.p) := (Finset.disjoint_union_right.mpr ⟨apart,tz⟩).mono_right d.sup
  have nx : t.x ∈ t.sites := by simp [Fork.sites]
  have ny : t.y ∈ t.sites := by simp [Fork.sites]
  have last : d.b ∈ vs d.p := List.mem_toFinset.mpr d.p.end_mem_support
  have ne : d.b ≠ t.x := fun eq ↦ Finset.disjoint_left.mp off nx (eq ▸ last)
  obtain ⟨q⟩ := makeLink link offZ (Finset.mem_inter.mp d.stop).1 gt.left ne (d.small small)
  have h1 : (d.p.append q.p).IsPath := joinPaths d.simple q.simple (by
    intro v hv hq; rw [q.sup] at hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · rfl
    · exact (q.fresh hv).elim
    · exact (Finset.disjoint_left.mp off nx hv).elim)
  have h2 : ((d.p.append q.p).append r).IsPath := joinPaths h1 hr (by
    intro v hv hvr; rw [rs] at hvr; rw [vs_append] at hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (Finset.disjoint_left.mp off hvr hv).elim
    · rw [q.sup] at hv; simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (Finset.disjoint_left.mp off hvr last).elim
      · exact (Finset.disjoint_left.mp tz hvr q.middle).elim
      · rfl)
  have st : sites (insert t T) = t.sites ∪ sites T := Finset.biUnion_insert ..
  have inc : g ∩ sites T ⊆ g ∩ sites (insert t T) := by
    rw [st]; intro v hv; obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨h₁, Finset.mem_union_right _ h₂⟩
  have newX : t.x ∈ g ∩ sites (insert t T) := Finset.mem_inter.mpr ⟨gt.left,st ▸ Finset.mem_union_left _ nx⟩
  have newY : t.y ∈ g ∩ sites (insert t T) := Finset.mem_inter.mpr ⟨gt.right,st ▸ Finset.mem_union_left _ ny⟩
  have endsub : {d.b,t.x} ⊆ g ∩ sites (insert t T) := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro (inc d.stop) newX
  refine ⟨⟨d.a, t.y, inc d.start, newY, _, h2, ?_, ?_, ?_, d.U ∪ es q.p,
    Finset.union_subset d.sub q.sub, (d.spokes.mono inc).union (q.spokes.mono endsub), ?_⟩⟩
  · simp only [Walk.length_append, q.len, rl]; omega
  · simp only [Walk.length_append, q.len, rl, Finset.card_insert_of_notMem fresh]; have := d.len; omega
  · rw [vs_append, vs_append, q.sup, rs, st]
    intro v hv; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    have := Finset.mem_inter.mp d.stop; have := q.middle
    rcases hv with ((hv | rfl | rfl | rfl) | hv)
    · have := Finset.mem_union.mp (d.sup hv); tauto
    all_goals tauto
  · simp only [es_append, d.edges, re, bodies, Finset.biUnion_insert]; ac_rfl

private lemma chain {B A : ES} {X g Z : VS} {D : ℕ} (hg : g ⊆ X) (offZ : Disjoint g Z)
    (clear : Disjoint (verts B) Z) (link : CanLink A g Z D) (T : Finset Fork)
    (good : ∀ a ∈ T, a.Good B X g) (apart : (T : Set Fork).PairwiseDisjoint Fork.sites)
    (small : T.card ≤ D+1) (hn : T.Nonempty) : Nonempty (Chain T A g Z) := by
  induction T using Finset.induction_on with
  | empty => simp at hn
  | @insert t T fresh ih =>
    have gt := good t (Finset.mem_insert_self ..)
    by_cases h : T.Nonempty
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at apart
      have sm := (Finset.card_le_card (Finset.subset_insert t T)).trans small
      obtain ⟨d⟩ := ih (fun _ hb ↦ good _ (Finset.mem_insert_of_mem hb)) apart.1 sm h
      exact extend hg offZ clear link d gt fresh sm ((Finset.disjoint_biUnion_right ..).mpr
        (fun b hb ↦ apart.2 b hb (fun eq ↦ fresh (eq ▸ hb))))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.insert_empty] at *; exact single hg gt

/-- The bill for a single (possibly empty) chunk. `U` is fresh even relative to
previous chunks. Every nonmiddle using a spoke also has a removed body edge. -/
lemma chunk {B R F : ES} {X g Z : VS} {D : ℕ} (hg : g ⊆ X) (offZ : Disjoint X Z)
    (clear : Disjoint (verts B) Z) (sep : Disjoint B R) (link : CanLink (R \ F) g Z D)
    (T : Finset Fork) (good : ∀ a ∈ T, a.Good B X g) (apart : (T : Set Fork).PairwiseDisjoint Fork.sites)
    (small : T.card ≤ D+1) : ∃ U ⊆ R \ F, Spokes g Z U ∧ (∀ x ∈ X, deg U x ≤ deg (bodies T) x) ∧
      cost (bodies T ∪ U) ≤ 1 := by
  by_cases hn : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; exact ⟨∅,by simp,by simp [Spokes],by simp,by simp⟩
  obtain ⟨d⟩ := chain hg (offZ.mono_left hg) clear link T good apart small hn
  have ne : d.b ≠ d.a := by
    intro eq; have hnil := d.simple.nil_iff_eq.mpr eq.symm
    have h0 := Walk.length_eq_zero_iff.mpr hnil; have := d.long; omega
  obtain ⟨q⟩ := makeLink link (offZ.mono_left hg) (Finset.mem_inter.mp d.stop).1
    (Finset.mem_inter.mp d.start).1 ne (d.small small)
  have hcy := closePaths d.simple q.simple d.long (by
    intro v hv hq; rw [q.sup] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact (q.fresh hv).elim
    · exact Or.inl rfl)
  let U := d.U ∪ es q.p
  have sub : U ⊆ R \ F := Finset.union_subset d.sub q.sub
  have cy : Cycle (bodies T ∪ U) := ⟨d.a, d.p.append q.p, hcy, by
    change es (d.p.append q.p) = _; rw [es_append, d.edges]; dsimp only [U]; ac_rfl⟩
  have spokes : Spokes (g ∩ sites T) Z U := d.spokes.union (q.spokes.mono (by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro d.stop d.start))
  refine ⟨U, sub, spokes.mono Finset.inter_subset_left, ?_, cost_piece (Or.inl cy)⟩
  intro x hx; by_cases he : ∃ e ∈ U, x ∈ e
  · obtain ⟨e, he, hx'⟩ := he; obtain ⟨t, ht, z, hz, rfl⟩ := spokes e he
    have xt : x = t := (Sym2.mem_iff.mp hx').resolve_right (fun eq ↦ Finset.disjoint_left.mp offZ hx (eq ▸ hz))
    have hv : x ∈ verts (bodies T) := by rw [verts_bodies, xt]; exact (Finset.mem_inter.mp ht).2
    have hd : Disjoint (bodies T) U := sep.mono (Finset.biUnion_subset.mpr fun a ha ↦ (good a ha).sub) (sub.trans Finset.sdiff_subset)
    have two := cy.deg_eq_two (verts_mono Finset.subset_union_left hv)
    rw [Lift.deg_add hd] at two; have := Lift.deg_pos hv; omega
  · have emp : U.filter (x ∈ ·) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e h ↦ he ⟨e,(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩)
    simp [deg, emp]

end EG.Wedge
