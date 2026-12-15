import Submission.Wings
import Submission.Switch

/-! Construct a wing by first choosing its joints, then resampling the three
middle strokes over their endpoints. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {s : Stroke V}

private def Joins (F : Canvas V) (x y : V) : Prop :=
  ∃ t : Stroke V, t.Good F ∧ t.p 0 = x ∧ t.p 12 = y

private lemma Joins.rev {x y : V} (h : Joins F x y) : Joins F y x := by
  obtain ⟨t,ht,hx,hy⟩ := h
  exact ⟨t.rev,ht.rev,hy,hx⟩

private lemma Joins.map {x y : V} (h : Joins F x y) {f : V → V} {S T : Finset V}
    (hf : CopyOver F.G F.d S T f) (hm : Maps F.a f) : Joins F (f x) (f y) := by
  obtain ⟨t,ht,hx,hy⟩ := h
  exact ⟨t.map f,ht.map hf hm,congrArg f hx,congrArg f hy⟩

private lemma Joins.rank {x y : V} (h : Joins F x y) : F.d {x,y} = 2 := by
  obtain ⟨t,ht,rfl,rfl⟩ := h
  exact ht.pair (Nat.zero_le 12) le_rfl (by decide)

private lemma pent_walk (hs : s.Good F) : Knows F.d (insert (s.p 0) s.colors) {s.p 12} :=
  hs.trace.walk (Nat.zero_le 12) le_rfl (Knows.mem (mem_insert_self ..))
    (Knows.sub (subset_insert ..))

/-- The labels contribute eleven dimensions over the two endpoints. If the
start is already known, we can also recover the end from the new labels. -/
private lemma Joins.fresh {x y : V} (h : Joins F x y) (P : Finset V) (hx : Knows F.d P {x}) :
    ∃ t : Stroke V, t.Good F ∧ t.p 0 = x ∧ t.p 12 = y ∧
      F.d (P ∪ t.colors) = F.d (insert y P) + 11 := by
  obtain ⟨t,ht,rfl,rfl⟩ := h
  obtain ⟨f,hf,hm⟩ := F.copy {t.p 0,t.p 12} P
  have e₀ : (t.map f).p 0 = t.p 0 := hf.fix _ (by simp)
  have e₁ : (t.map f).p 12 = t.p 12 := hf.fix _ (by simp)
  have ht' := ht.map hf hm
  refine ⟨t.map f,ht',e₀,e₁,?_⟩
  have h₀ : Knows F.d (P ∪ (t.map f).colors) {(t.map f).p 0} := by
    rw [e₀]
    exact hx.up F.D subset_union_left
  have h₁ := ht'.trace.walk (Nat.zero_le 12) le_rfl h₀ (Knows.sub subset_union_right)
  have he := (h₀.pair F.D h₁).eq
  rw [e₀,e₁,Stroke.map_colors] at he
  rw [Stroke.map_colors]
  dcalc [hf.fresh t.colors,he,(hx.up F.D (subset_insert (t.p 12) P)).eq,
    (pent_walk ht).eq,ht.gen (Nat.zero_le 12),ht.pair (Nat.zero_le 12) le_rfl (by decide)]

/-- Copy over the end of `s` to get an independent start `r`. Copy both
strokes together over their starts to get a new common end `q`. -/
private lemma pent_corner (hs : s.Good F) :
    ∃ r q : V, Joins F (s.p 12) r ∧ Joins F r q ∧ Joins F (s.p 0) q ∧
      F.d ({s.p 0,r,q} ∪ s.colors) = 15 := by
  have a : Joins F (s.p 0) (s.p 12) := ⟨s,hs,rfl,rfl⟩
  obtain ⟨f,hf,hm⟩ := F.copy {s.p 12} (insert (s.p 0) s.colors)
  have b : Joins F (f (s.p 0)) (s.p 12) :=
    ⟨s.map f,hs.map hf hm,rfl,hf.fix _ (mem_singleton_self _)⟩
  have hr : F.d {f (s.p 0)} = 1 := (hs.map hf hm).unit (Nat.zero_le 12)
  let S := {s.p 12} ∪ insert (s.p 0) s.colors
  have hi : F.d (insert (f (s.p 0)) S) = F.d {f (s.p 0)} + F.d S := by
    unfold S
    dcalc [hf.fresh1 (s.p 0),hr,a.rank,hs.unit (i := 12) le_rfl]
  obtain ⟨g,hg,gn⟩ := F.copy {s.p 0,f (s.p 0)} (insert (s.p 12) s.colors)
  refine ⟨f (s.p 0),g (s.p 12),b.rev,?_,?_,?_⟩
  · simpa only [hg.fix (f (s.p 0)) (by simp)] using b.map hg gn
  · simpa only [hg.fix (s.p 0) (by simp)] using a.map hg gn
  · have hq := hg.middle F.D (C := {s.p 0,f (s.p 0)} ∪ s.colors) {s.p 12}
      subset_union_left (by dsub)
    dcalc [hq, F.D.indep1 hi (show {s.p 0,s.p 12} ⊆ S by unfold S; dsub),
      F.D.indep1 hi (show {s.p 0} ⊆ S by unfold S; dsub),
      F.D.indep1 hi (show insert (s.p 0) s.colors ⊆ S from subset_union_right),
      hr,a.rank,hs.unit (Nat.zero_le 12),hs.gen (Nat.zero_le 12)]

theorem pentagon (hs : s.Good F) : ∃ w : Wing V, w.Ok F := by
  obtain ⟨r,q,hzr,hrq,hxq,h15⟩ := pent_corner hs
  -- Copy the two strokes starting at `s.p 0` over the original labels and
  -- the new joints. Their copied start contributes one more dimension.
  have h14 : F.d ({r,q} ∪ s.colors) = 14 := by
    dcalc [h15,F.D.add1 (s.p 0) ({r,q} ∪ s.colors),hs.unit (Nat.zero_le 12),
      F.D.sub {r,q} s.colors,hrq.rank,hs.colors]
  obtain ⟨f,hf,hm⟩ := F.copy ({r,q} ∪ s.colors) {s.p 0}
  have he : (s.map f).label = s.label :=
    funext fun i => hf.fix _ (mem_union_right _ (s.label_mem i))
  have hqu : Joins F q (f (s.p 0)) := by
    simpa only [hf.fix q (by simp)] using (hxq.map hf hm).rev
  have h16 : F.d ({s.p 0,r,q,f (s.p 0)} ∪ s.colors) = 16 := by
    dcalc [hf.fresh1 (s.p 0),h15,h14]
  -- Work backwards, trading each joint for the labels of its incoming stroke.
  obtain ⟨d,hd,dq,du,rd⟩ := hqu.fresh ({s.p 0,r,q} ∪ s.colors) (Knows.sub (by dsub))
  obtain ⟨c,hc,cr,cq,rc⟩ := hrq.fresh ({s.p 0,r} ∪ s.colors ∪ d.colors) (Knows.sub (by dsub))
  obtain ⟨b,hb,bz,br,rb⟩ := hzr.fresh (insert (s.p 0) s.colors ∪ c.colors ∪ d.colors)
    ((pent_walk hs).up F.D (by dsub))
  refine ⟨⟨s,b,c,d,s.map f⟩,hs,hb,hc,hd,hs.map hf hm,bz,cr.trans br.symm,
    dq.trans cq.symm,du.symm,he,?_⟩
  change F.d (insert (s.p 0) (s.colors ∪ (b.colors ∪ c.colors ∪ d.colors))) = 49
  dcalc [h16,rd,rc,rb]

end EP713
