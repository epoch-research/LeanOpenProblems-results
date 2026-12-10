import Submission.ReadyFamily184

/-! Splitting a ribbon between complete excursions, including at its ends. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

abbrev spread (r : List (V × V)) := r.flatMap fun a => [a.1,a.2]

def extRun (p : Ribbon V) (s : List (V × V)) : Ribbon V := ⟨p.flag,p.start,p.run ++ s⟩
def nextRun (p : Ribbon V) (s : List (V × V)) : Ribbon V := ⟨p.flag,p.stop,s⟩

@[simp] theorem stop_nil (f : Option Bool) (x : V) : (Ribbon.mk f x []).stop = x := rfl
@[simp] theorem stop_cons (f : Option Bool) (x l z : V) (r : List (V × V)) :
    (Ribbon.mk f x ((l,z)::r)).stop = (Ribbon.mk f z r).stop := List.getLastD_cons

@[simp] theorem next_cons (f : Option Bool) (x l z : V) (r s : List (V × V)) :
    nextRun ⟨f,x,(l,z)::r⟩ s = nextRun ⟨f,z,r⟩ s := by simp only [nextRun,stop_cons]

@[simp] theorem stop_ext (p : Ribbon V) (s : List (V × V)) : (extRun p s).stop = (nextRun p s).stop := by
  obtain ⟨f,x,r⟩ := p
  induction r generalizing x with
  | nil => rfl
  | cons v r ih => obtain ⟨l,z⟩ := v; rw [next_cons]; exact (stop_cons f x l z (r ++ s)).trans (ih z)

@[simp] theorem trips_ext (p : Ribbon V) (s : List (V × V)) :
    (extRun p s).trips = p.trips ++ (nextRun p s).trips := by
  obtain ⟨f,x,r⟩ := p
  induction r generalizing x with
  | nil => rfl
  | cons v r ih => obtain ⟨l,z⟩ := v; rw [next_cons]; exact congrArg (List.cons (x,l,z)) (ih z)

theorem end_mem_word {x y : V} {w : List V} (he : s(x,y) ∈ edgeListSet w) : x ∈ w ∧ y ∈ w := by
  induction w using List.twoStepInduction with
  | nil => simp [edgeListSet,lineEdges] at he
  | singleton a => simp [edgeListSet,lineEdges] at he
  | cons_cons a b w _ ih =>
    change _ ∈ ((s(a,b)) :: lineEdges (b::w)).toFinset at he
    rcases List.mem_cons.mp (List.mem_toFinset.mp he) with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    · obtain ⟨h₁,h₂⟩ := ih b (List.mem_toFinset.mpr h)
      exact ⟨List.mem_cons_of_mem _ h₁,List.mem_cons_of_mem _ h₂⟩

@[simp] theorem edges_nil (f : Option Bool) (x : V) : (Ribbon.mk f x []).edges = ∅ := rfl
@[simp] theorem edges_cons (f : Option Bool) (x l z : V) (r : List (V × V)) :
    (Ribbon.mk f x ((l,z)::r)).edges = insert s(x,l) (insert s(l,z) (Ribbon.mk f z r).edges) := by
  simp [Ribbon.edges,Ribbon.word,edgeListSet,lineEdges]

@[simp] theorem edges_ext (p : Ribbon V) (s : List (V × V)) :
    (extRun p s).edges = p.edges ∪ (nextRun p s).edges := by
  obtain ⟨f,x,r⟩ := p
  induction r generalizing x with
  | nil => simp [extRun,nextRun]
  | cons v r ih =>
    obtain ⟨l,z⟩ := v
    change (Ribbon.mk f x ((l,z)::(r++s))).edges = _
    rw [edges_cons,show (Ribbon.mk f z (r++s)).edges = _ from ih z,edges_cons,Finset.insert_union,Finset.insert_union,next_cons]

/-- Disjointness here is for *positions* of excursions: even equal-valued
ribbons would have to have disjoint edge sets. -/
theorem disjoint_cut (p : Ribbon V) (s : List (V × V)) (hn : (extRun p s).word.Nodup) :
    Disjoint p.edges (nextRun p s).edges := by
  obtain ⟨f,x,r⟩ := p
  induction r generalizing x with
  | nil => simp
  | cons v r ih =>
    obtain ⟨l,z⟩ := v
    change (x :: l :: (extRun ⟨f,z,r⟩ s).word).Nodup at hn
    have d := ih z hn.of_cons.of_cons
    have sub : (nextRun ⟨f,z,r⟩ s).edges ⊆ (extRun ⟨f,z,r⟩ s).edges := by rw [edges_ext]; exact Finset.subset_union_right
    rw [next_cons]
    change Disjoint (Ribbon.mk f x ((l,z)::r)).edges (nextRun ⟨f,z,r⟩ s).edges
    rw [edges_cons,Finset.disjoint_insert_left,Finset.disjoint_insert_left]
    exact ⟨fun h => (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ (end_mem_word (sub h)).1),
      fun h => (List.nodup_cons.mp hn.of_cons).1 (end_mem_word (sub h)).1,d⟩

structure Slice (q p : Ribbon V) : Prop where
  flag : q.flag = p.flag
  word : q.word.Sublist p.word
  anc : q.anchors ⊆ p.anchors
  run : q.run ⊆ p.run
  edges : q.edges ⊆ p.edges
  trips : q.trips ⊆ p.trips

theorem Slice.refl (p : Ribbon V) : Slice p p := ⟨rfl,.refl _,fun _ h => h,fun _ h => h,Finset.Subset.rfl,fun _ h => h⟩
theorem Slice.trans {p q r : Ribbon V} (h : Slice p q) (k : Slice q r) : Slice p r :=
  ⟨h.flag.trans k.flag, h.word.trans k.word,fun _ ha => k.anc (h.anc ha),fun _ ha => k.run (h.run ha),
    h.edges.trans k.edges,fun _ ha => k.trips (h.trips ha)⟩

theorem Slice.ok {p q : Ribbon V} (h : Slice q p) (hp : RibbonOK F p) (hq : q.run ≠ []) : RibbonOK F q := by
  refine ⟨hq,h.word.nodup hp.simple,fun _ ha => hp.activeAnc _ (h.anc ha),h.edges.trans hp.sub,
    fun g hg v hv => hp.reg g (h.flag.symm.trans hg) v (h.word.subset hv),?_⟩
  intro hf; obtain ⟨hm,hc⟩ := hp.exc (h.flag.symm.trans hf)
  exact ⟨fun _ ha => hm _ (h.run ha),fun x hx => (hc x (h.anc hx)).trans
    (hc q.start (h.anc List.mem_cons_self)).symm⟩

theorem cut_left (p : Ribbon V) (s : List (V × V)) : Slice p (extRun p s) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp only [Ribbon.word,extRun,List.flatMap_append]; exact (List.sublist_append_left ..).cons_cons _
  · simp only [Ribbon.anchors,extRun,List.map_append]; exact ((List.sublist_append_left ..).cons_cons _).subset
  · exact (List.sublist_append_left ..).subset
  · rw [edges_ext]; exact Finset.subset_union_left
  · rw [trips_ext]; exact (List.sublist_append_left ..).subset

theorem cut_right (p : Ribbon V) (s : List (V × V)) : Slice (nextRun p s) (extRun p s) := by
  have words : (nextRun p s).word.Sublist (extRun p s).word ∧ (nextRun p s).anchors.Sublist (extRun p s).anchors := by
    obtain ⟨f,x,r⟩ := p
    induction r generalizing x with
    | nil => exact ⟨.refl _,.refl _⟩
    | cons v r ih => obtain ⟨l,z⟩ := v; rw [next_cons]; exact ⟨((ih z).1.cons l).cons x,(ih z).2.cons x⟩
  refine ⟨rfl,words.1,words.2.subset,(List.sublist_append_right ..).subset,?_,?_⟩
  · rw [edges_ext]; exact Finset.subset_union_right
  · rw [trips_ext]; exact (List.sublist_append_right ..).subset

theorem stop_in_anchors (p : Ribbon V) : p.stop ∈ p.anchors := by
  obtain ⟨f,x,r⟩ := p
  induction r generalizing x with
  | nil => exact List.mem_cons_self
  | cons v r ih => obtain ⟨l,z⟩ := v; rw [stop_cons]; exact List.mem_cons_of_mem x (ih z)

theorem distinct_ends {p : Ribbon V} (hs : p.word.Nodup) (hr : p.run ≠ []) : p.start ≠ p.stop := by
  obtain ⟨f,x,r⟩ := p
  cases r with
  | nil => exact (hr rfl).elim
  | cons v r =>
    obtain ⟨l,z⟩ := v
    have hm : ∀ q : Ribbon V, q.stop ∈ q.word := by
      rintro ⟨g,a,d⟩; induction d generalizing a with
      | nil => exact List.mem_cons_self
      | cons b d ih => obtain ⟨b,c⟩ := b; rw [stop_cons]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (ih c))
    rw [stop_cons]
    exact fun h => (List.nodup_cons.mp hs).1 (h ▸ List.mem_cons_of_mem l (hm ⟨f,z,r⟩))

theorem arm_mem (p : Ribbon V) {a : Tri V} (h : a ∈ p.trips) : s(a.1,a.2.1) ∈ p.edges := by
  obtain ⟨f,x,r⟩ := p
  induction r generalizing x with
  | nil => simp [Ribbon.trips,Ribbon.tripSeq] at h
  | cons v r ih =>
    obtain ⟨l,z⟩ := v
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact edges_cons .. ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih z h))

end EG184.Readying
