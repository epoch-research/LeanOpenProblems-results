import Submission.PortTrim

/-! Real endpoint ports. Inject the primary neighbours of each eligible owner into its free
fan. An incident primary edge is a private key for a segment at that vertex. -/
namespace EG.Port
open Finset OrderTools
variable {V : Type*} [DecidableEq V]

/-- Edge pool with the given tails and head lists. -/
def fanPool (A : Finset V) (g : V → Finset V) : Ed V := A.biUnion (fun w => (g w).image (s(w,·)))

def Avoids (E : Ed V) (H : Finset V) := ∀ x y, s(x,y) ∈ E → x ∉ H ∧ y ∉ H

def Segment.ends (i : Segment V) : Finset V := {i.a,i.b}

@[simp] theorem Segment.mem_ends {i : Segment V} {v : V} : v ∈ i.ends ↔ v = i.a ∨ v = i.b := by simp [ends]

theorem Segment.ends_mem {i : Segment V} {v : V} (hv : v ∈ i.ends) : v ∈ i.vs := by
  rcases Segment.mem_ends.mp hv with rfl | rfl <;> simp [Segment.vs]

abbrev Ports (V : Type*) := Segment V → V → V

def Segment.extra (s : Ports V) (i : Segment V) : Ed V := i.ends.image (fun v => s(v,s i v))

def Segment.full (s : Ports V) (i : Segment V) : Ed V := i.pri ∪ i.extra s

theorem Segment.full_eq (s : Ports V) (i : Segment V) :
    i.full s = ed (((s i i.a)::i.vs) ++ [s i i.b]) := by
  change _ = ed (((s i i.a :: i.a :: i.mid) ++ [i.b]) ++ [s i i.b])
  rw [List.append_assoc]
  change _ = ed ((s i i.a :: i.a :: i.mid) ++ i.b :: [s i i.b])
  rw [ed_at (s i i.a :: i.a :: i.mid) i.b]
  change _ = ed (s i i.a :: i.a :: (i.mid ++ [i.b])) ∪ ed [i.b,s i i.b]
  rw [ed_cons_cons]; change _ = insert s(s i i.a,i.a) i.pri ∪ _
  simp only [full,extra,ends,image_insert,image_singleton,ed,links,List.toFinset_cons,List.toFinset_nil,
    insert_empty_eq,Sym2.eq_swap (a := s i i.a) (b := i.a)]
  ext e; simp

/-- Keyed at an actual incident primary neighbour, even when the vertex is internal. -/
noncomputable def key (i : Segment V) (x : V) : V := by
  classical
  exact if h : ∃ y, s(x,y) ∈ i.pri then Classical.choose h else x

theorem key_mem {i : Segment V} {x : V} (hx : x ∈ i.vs) : s(x,key i x) ∈ i.pri := by
  have h : ∃ y, s(x,y) ∈ i.pri := incident (l := i.vs) (by simp) hx
  rw [key,dif_pos h]
  exact Classical.choose_spec h

theorem pri_sub {T : Finset (Segment V)} {E : Ed V} (h : pool T ⊆ E) {i : Segment V} (hi : i ∈ T) :
    i.pri ⊆ E := (subset_biUnion_of_mem Segment.pri hi).trans h

theorem key_ne {T : Finset (Segment V)} (ht : Separate T) {i j : Segment V} (hi : i ∈ T) (hj : j ∈ T)
    (hij : i ≠ j) {x : V} (hx : x ∈ i.vs) (hx' : x ∈ j.vs) : key i x ≠ key j x := by
  intro he
  exact Finset.disjoint_left.mp (ht i hi j hj hij) (key_mem hx) (he ▸ key_mem hx')

theorem vertex_avoids {E : Ed V} {H : Finset V} {i : Segment V} (hE : i.pri ⊆ E) (hH : Avoids E H)
    {v : V} (hv : v ∈ i.vs) : v ∉ H := (hH _ _ (hE (key_mem hv))).1

variable [Fintype V]

theorem local_load {T : Finset (Segment V)} {E : Ed V} (ht : Separate T) (hT : pool T ⊆ E) (v : V) :
    (T.filter (fun i => v ∈ i.vs)).card ≤ (nbr E v).card := by
  apply card_le_card_of_injOn (fun i => key i v)
  · intro i hi; exact mem_nbr.mpr (pri_sub hT (mem_filter.mp hi).1 (key_mem (mem_filter.mp hi).2))
  · intro i hi j hj he; by_contra h
    exact key_ne ht (mem_filter.mp hi).1 (mem_filter.mp hj).1 h (mem_filter.mp hi).2 (mem_filter.mp hj).2 he

private theorem assign_keys (E : Ed V) (g : V → Finset V) (A : Finset V)
    (hc : ∀ w ∈ A, (nbr E w).card ≤ (g w).card) :
    ∃ f : V → V → V, ∀ w ∈ A, Set.MapsTo (f w) (nbr E w) (g w) ∧ Set.InjOn (f w) (nbr E w) := by
  classical
  have he (w : V) (hw : w ∈ A) : Nonempty (↥(nbr E w) ↪ ↥(g w)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hc w hw)
  let f := fun w y => if h : w ∈ A ∧ y ∈ nbr E w then ((he w h.1).some ⟨y,h.2⟩).val else w
  refine ⟨f,fun w hw => ⟨?_,?_⟩⟩
  · intro y hy; change y ∈ nbr E w at hy; change f w y ∈ g w; simpa only [f,dif_pos (And.intro hw hy)] using ((he w hw).some ⟨y,hy⟩).property
  · intro x hx y hy hxy
    change x ∈ nbr E w at hx; change y ∈ nbr E w at hy
    simp only [f,dif_pos (And.intro hw hx),dif_pos (And.intro hw hy)] at hxy
    exact congrArg Subtype.val ((he w hw).some.injective (Subtype.ext hxy))

/-- Assign both ends of every segment simultaneously. `U` contains precisely those assigned
spokes (not the whole dictionary); the owner cap does not bound incoming spokes at a hub. -/
theorem assign_spokes {E : Ed V} {S W H : Finset V} {D : ℕ} {g : V → Finset V}
    (hW : W ⊆ S) (hd : ∀ w ∈ S, (nbr E w).card ≤ D) (ha : Avoids E H)
    (hg : ∀ w ∈ W \ H, g w ⊆ H) (hc : ∀ w ∈ W \ H, D ≤ (g w).card)
    {T : Finset (Segment V)} (hv : Valid W D T) (ht : Separate T) (hT : pool T ⊆ E) :
    ∃ s : Ports V, (∀ i ∈ T, ∀ v ∈ i.ends, s i v ∈ H) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (i.full s) (j.full s)) ∧
      let U := T.biUnion (Segment.extra s)
      Disjoint E U ∧ U ⊆ fanPool (W \ H) g ∧ (∀ w ∉ H, (nbr U w).card ≤ D) := by
  classical
  obtain ⟨f,hf⟩ := assign_keys E g (W\H) (fun w hw => (hd w (hW (mem_sdiff.mp hw).1)).trans (hc w hw))
  let s : Ports V := fun i v => f v (key i v)
  let U := T.biUnion (Segment.extra s)
  have own (i : Segment V) (hi : i ∈ T) {v : V} (he : v ∈ i.ends) : v ∈ W\H := by
    refine mem_sdiff.mpr ⟨?_,vertex_avoids (pri_sub hT hi) ha (Segment.ends_mem he)⟩
    rcases Segment.mem_ends.mp he with rfl|rfl
    · exact (hv i hi).2.2.1
    · exact (hv i hi).2.2.2
  have kn (i : Segment V) (hi : i ∈ T) {v : V} (he : v ∈ i.ends) : key i v ∈ nbr E v :=
    mem_nbr.mpr (pri_sub hT hi (key_mem (Segment.ends_mem he)))
  have cand (i : Segment V) (hi : i ∈ T) {v : V} (he : v ∈ i.ends) : s i v ∈ g v :=
    (hf v (own i hi he)).1 (kn i hi he)
  have hub (i : Segment V) (hi : i ∈ T) (v : V) (he : v ∈ i.ends) : s i v ∈ H := hg v (own i hi he) (cand i hi he)
  have dis : Disjoint E U := by
    rw [Finset.disjoint_left]; intro e hed heu; obtain ⟨i,hi,he⟩ := mem_biUnion.mp heu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact (ha _ _ hed).2 (hub i hi v hv)
  refine ⟨s,hub,?_,dis,?_,?_⟩
  · intro i hi j hj hij
    have exsep : Disjoint (i.extra s) (j.extra s) := by
      rw [Finset.disjoint_left]; intro e he he'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      obtain ⟨v,hv,heq⟩ := mem_image.mp he'
      rcases Sym2.eq_iff.mp heq with ⟨rfl,hh⟩ | ⟨hvh,_⟩
      · exact key_ne ht hi hj hij (Segment.ends_mem hu) (Segment.ends_mem hv)
          ((hf v (own i hi hu)).2 (kn i hi hu) (kn j hj hv) hh.symm)
      · exact (mem_sdiff.mp (own j hj hv)).2 (hvh ▸ hub i hi u hu)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ht i hi j hj hij,
      dis.mono (pri_sub hT hi) (subset_biUnion_of_mem _ hj)⟩,disjoint_union_right.mpr
      ⟨(dis.mono (pri_sub hT hj) (subset_biUnion_of_mem _ hi)).symm,exsep⟩⟩
  · intro e he; obtain ⟨i,hi,he⟩ := mem_biUnion.mp he; obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨v,own i hi hv,mem_image.mpr ⟨_,cand i hi hv,rfl⟩⟩
  · intro w hw
    have sub : nbr U w ⊆ (nbr E w).image (f w) := by
      intro y hy; obtain ⟨i,hi,he⟩ := mem_biUnion.mp (mem_nbr.mp hy)
      obtain ⟨v,hv,heq⟩ := mem_image.mp he
      rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨_,heq⟩
      · exact mem_image.mpr ⟨_,kn i hi hv,rfl⟩
      · exact (hw (heq ▸ hub i hi v hv)).elim
    by_cases hws : w ∈ S
    · exact ((card_le_card sub).trans card_image_le).trans (hd w hws)
    · have h0 : nbr U w = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro y hy
        obtain ⟨i,hi,he⟩ := mem_biUnion.mp (mem_nbr.mp hy); obtain ⟨v,hv,heq⟩ := mem_image.mp he
        rcases Sym2.eq_iff.mp heq with ⟨rfl,_⟩ | ⟨_,heq⟩
        · exact hws (hW (mem_sdiff.mp (own i hi hv)).1)
        · exact hw (heq ▸ hub i hi v hv)
      change (nbr U w).card ≤ D; simp [h0]

end EG.Port
