import FormalConjecturesUtil

/-!
# Canonicalization in a partite graph

There are three kinds of specified pairs: red edges, blue edges and marked
pairs. A Hales–Jewett step focusses the marked pairs between two parts, so
that the color of each such pair in an arbitrary graph depends only on its
parts. When the colors of the constraints respect the parts, this can also
preserve the condition that a blue pair has no red two-step path.
-/

namespace Erdos61.Partite

open Combinatorics Finset Function

inductive Ink
  | red | blue | mark
  deriving DecidableEq

open Ink

/-- A partially edge-colored graph with parts indexed by `I`. -/
structure Web (I X : Type) where
  part : X → I
  E : Ink → X → X → Prop
  flip : ∀ {c x y}, E c x y → E c y x
  sep : ∀ {c x y}, E c x y → part x ≠ part y
  uniq : ∀ {c d x y}, E c x y → E d x y → c = d

variable {I X Y Z : Type}

namespace Web

def Distant (W : Web I X) : Prop :=
  ∀ ⦃x y z⦄, W.E blue x z → W.E red x y → W.E red y z → False

def Aligned (W : Web I X) : Prop :=
  ∀ ⦃c d x y u v⦄, W.E c x y → W.E d u v → W.part x = W.part u → W.part y = W.part v → c = d

def Strong (W : Web I X) : Prop := W.Aligned ∧ W.Distant

structure Preserves (W : Web I X) (W' : Web I Y) (f : X ↪ Y) : Prop where
  part : ∀ x, W'.part (f x) = W.part x
  edge : ∀ ⦃c x y⦄, W.E c x y → W'.E c (f x) (f y)

lemma Preserves.trans {W : Web I X} {W' : Web I Y} {W'' : Web I Z}
    {f : X ↪ Y} {g : Y ↪ Z} (h : W.Preserves W' f) (h' : W'.Preserves W'' g) :
    W.Preserves W'' (f.trans g) :=
  ⟨fun x => (h'.part (f x)).trans (h.part x), fun _ _ _ he => h'.edge (h.edge he)⟩

variable (W : Web I X) (a b : I)

abbrev Pair := {p : X × X // W.E mark p.1 p.2 ∧ W.part p.1 = a ∧ W.part p.2 = b}

variable {ι : Type}

abbrev Space (ι : Type) := I × (ι → X) × Option (ι → Option (W.Pair a b))

def shared (x : X) : Prop := W.part x = a ∨ W.part x = b

section Lift
variable [DecidableEq I]

noncomputable def imagePoint (l : Line (W.Pair a b) ι) (x : X) : W.Space a b ι := by
  classical
  exact (W.part x, (fun i => (l.idxFun i).elim x fun p =>
    if W.part x = a then p.val.1 else p.val.2),
    if W.shared a b x then none else some l.idxFun)

variable {W a b}

@[simp] lemma imagePoint_part (l : Line (W.Pair a b) ι) (x : X) :
    (W.imagePoint a b l x).1 = W.part x := rfl

lemma imagePoint_free {l : Line (W.Pair a b) ι} {i : ι} (hi : l.idxFun i = none) (x : X) :
    (W.imagePoint a b l x).2.1 i = x := by simp [imagePoint,hi]

lemma imagePoint_injective (l : Line (W.Pair a b) ι) : Injective (W.imagePoint a b l) := by
  intro x y he
  obtain ⟨i,hi⟩ := l.proper
  exact (imagePoint_free hi x).symm.trans ((congrArg (fun z => z.2.1 i) he).trans
    (imagePoint_free hi y))

lemma same_part {l m : Line (W.Pair a b) ι} {x y : X}
    (h : W.imagePoint a b l x = W.imagePoint a b m y) : W.part x = W.part y :=
  congrArg Prod.fst h

lemma private_point {l m : Line (W.Pair a b) ι} {x y : X}
    (h : W.imagePoint a b l x = W.imagePoint a b m y) (hx : ¬ W.shared a b x) :
    l = m := by
  have hy : ¬ W.shared a b y := by unfold shared at *; rwa [← same_part h]
  have ht := congrArg (fun z => z.2.2) h
  have he : l.idxFun = m.idxFun := by simpa [imagePoint,hx,hy] using ht
  cases l
  cases m
  obtain rfl := he
  rfl

omit [DecidableEq I] in
lemma parts_or {x y : X} {c : Ink} (h : W.E c x y)
    (hx : W.shared a b x) (hy : W.shared a b y) :
    W.part x = a ∧ W.part y = b ∨ W.part x = b ∧ W.part y = a := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (W.sep h (hx.trans hy.symm)).elim
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hx,hy⟩
  · exact (W.sep h (hx.trans hy.symm)).elim

lemma shared_mark {l : Line (W.Pair a b) ι} {i : ι} {p : W.Pair a b}
    (hi : l.idxFun i = some p) {x y : X} {c : Ink} (h : W.E c x y)
    (hx : W.shared a b x) (hy : W.shared a b y) :
    W.E mark ((W.imagePoint a b l x).2.1 i) ((W.imagePoint a b l y).2.1 i) := by
  rcases parts_or h hx hy with ⟨ha,hb⟩|⟨hb,ha⟩
  · have ne : W.part y ≠ a := fun he => W.sep h (ha.trans he.symm)
    simpa [imagePoint,hi,ha,ne] using p.property.1
  · have ne : W.part x ≠ a := fun he => W.sep h (he.trans ha.symm)
    simpa [imagePoint,hi,ha,ne] using W.flip p.property.1

lemma overlapping {l m : Line (W.Pair a b) ι} {x y x' y' : X} {c d : Ink}
    (hx : W.imagePoint a b l x = W.imagePoint a b m x')
    (hy : W.imagePoint a b l y = W.imagePoint a b m y')
    (hc : W.E c x y) (hd : W.E d x' y') : c = d ∨ c = mark := by
  obtain ⟨i,hi⟩ := l.proper
  have ex : (W.imagePoint a b m x').2.1 i = x := by rw [← hx, imagePoint_free hi]
  have ey : (W.imagePoint a b m y').2.1 i = y := by rw [← hy, imagePoint_free hi]
  by_cases h : l = m
  · subst m
    rw [imagePoint_injective l hx, imagePoint_injective l hy] at hc
    exact Or.inl (W.uniq hc hd)
  cases e : m.idxFun i with
  | none =>
    rw [imagePoint_free e] at ex ey
    rw [← ex,← ey] at hc
    exact Or.inl (W.uniq hc hd)
  | some p =>
    have he := shared_mark e hd (by_contra fun t => h (private_point hx.symm t).symm)
      (by_contra fun t => h (private_point hy.symm t).symm)
    rw [ex,ey] at he
    exact Or.inr (W.uniq hc he)

variable (W a b)

def lift (ι : Type) : Web I (W.Space a b ι) where
  part := Prod.fst
  E c u v := ∃ (l : Line (W.Pair a b) ι) (x y : X), W.E c x y ∧
    W.imagePoint a b l x = u ∧ W.imagePoint a b l y = v
  flip := by
    rintro c u v ⟨l,x,y,h,rfl,rfl⟩
    exact ⟨l,y,x,W.flip h,rfl,rfl⟩
  sep := by
    rintro c u v ⟨l,x,y,h,rfl,rfl⟩
    exact W.sep h
  uniq := by
    rintro c d u v ⟨l,x,y,h,rfl,rfl⟩ ⟨m,x',y',h',hx,hy⟩
    rcases overlapping hx.symm hy.symm h h' with hd|hd
    · exact hd
    rcases overlapping hx hy h' h with he|he
    · exact he.symm
    exact hd.trans he.symm

variable {W a b}

omit [DecidableEq I] in
lemma not_shared_both (h : W.Aligned) (p : W.Pair a b) {c : Ink} {x y : X}
    (hxy : W.E c x y) (hc : c ≠ mark) (hx : W.shared a b x) (hy : W.shared a b y) : False := by
  have ⟨hp,h1,h2⟩ := p.property
  rcases parts_or hxy hx hy with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact hc (h hxy hp (ha.trans h1.symm) (hb.trans h2.symm))
  · exact hc (h (W.flip hxy) hp (ha.trans h1.symm) (hb.trans h2.symm))

lemma lift_strong (h : W.Strong) (p : W.Pair a b) (ι : Type) : (W.lift a b ι).Strong := by
  constructor
  · rintro c d _ _ _ _ ⟨l,x,y,he,rfl,rfl⟩ ⟨m,u,v,he',rfl,rfl⟩ hx hy
    exact h.1 he he' hx hy
  rintro _ _ _ ⟨l,x,z,hb,rfl,rfl⟩ ⟨m,x',y,hr,hx,rfl⟩ ⟨n,y',z',hr',hy,hz⟩
  have h1 : m = l ∨ n = l := by
    by_contra! ht
    exact not_shared_both h.1 p hb (by decide)
      (by_contra fun u => ht.1 (private_point hx.symm u).symm)
      (by_contra fun u => ht.2 (private_point hz.symm u).symm)
  have h2 : n = m ∨ n = l := by
    by_contra! ht
    exact not_shared_both h.1 p hr' (by decide)
      (by_contra fun u => ht.1 (private_point hy u))
      (by_contra fun u => ht.2 (private_point hz u))
  have h3 : m = l ∨ m = n := by
    by_contra! ht
    exact not_shared_both h.1 p hr (by decide)
      (by_contra fun u => ht.1 (private_point hx u))
      (by_contra fun u => ht.2 (private_point hy.symm u))
  have hm : m = l := by grind
  have hn : n = l := by grind
  subst m n
  rw [imagePoint_injective l hx] at hr
  rw [imagePoint_injective l hy, imagePoint_injective l hz] at hr'
  exact h.2 hb hr hr'

lemma image_pair (l : Line (W.Pair a b) ι) (p : W.Pair a b) :
    W.imagePoint a b l p.val.1 = (a, (fun i => (l p i).val.1), none) ∧
    W.imagePoint a b l p.val.2 = (b, (fun i => (l p i).val.2), none) := by
  have ⟨hp,h1,h2⟩ := p.property
  have hn : b ≠ a := fun h => W.sep hp (h1.trans (h2.trans h).symm)
  simp only [imagePoint,shared,h1,h2,hn,or_true,true_or,if_true,if_false,Prod.mk.injEq,
    true_and,and_true]
  constructor <;> funext i <;> cases h : l.idxFun i <;> simp [h]

end Lift

/-- In the marked pairs over `S`, the parts determine adjacency. -/
def Canonical (G : SimpleGraph X) (S : Finset (I × I)) : Prop :=
  ∀ ⦃x y u v⦄, W.E mark x y → W.E mark u v →
    W.part x = W.part u → W.part y = W.part v → (W.part x,W.part y) ∈ S →
    (G.Adj x y ↔ G.Adj u v)

variable {W}

lemma Preserves.pull {W' : Web I Y} {f : X ↪ Y} (hf : W.Preserves W' f)
    {G : SimpleGraph Y} {S : Finset (I × I)} (hc : W'.Canonical G S) :
    W.Canonical (G.comap f) S := by
  intro x y u v h1 h2 hx hy hs
  exact hc (hf.edge h1) (hf.edge h2) (by simp only [hf.part,hx])
    (by simp only [hf.part,hy]) (by simp only [hf.part,hs])

variable (W)

def CanFocus (S : Finset (I × I)) : Prop :=
  ∃ (Y : Type) (_ : Finite Y) (U : Web I Y), (W.Strong → U.Strong) ∧
    ∀ G : SimpleGraph Y, ∃ f : X ↪ Y, W.Preserves U f ∧ W.Canonical (G.comap f) S

lemma focus_pair [Finite I] [Finite X] : W.CanFocus {(a,b)} := by
  classical
  by_cases h : Nonempty (W.Pair a b)
  · obtain ⟨ι,_,hι⟩ := Line.exists_mono_in_high_dimension (W.Pair a b) Bool
    refine ⟨W.Space a b ι, inferInstance, W.lift a b ι, fun t => lift_strong t h.some ι, ?_⟩
    intro G
    let C (w : ι → W.Pair a b) :=
      decide (G.Adj (a, (fun i => (w i).val.1), none) (b, (fun i => (w i).val.2), none))
    obtain ⟨l, c, hc⟩ := hι C
    let f : X ↪ W.Space a b ι := ⟨W.imagePoint a b l,imagePoint_injective l⟩
    have hm (p : W.Pair a b) : G.Adj (f p.val.1) (f p.val.2) ↔ c = true := by
      change G.Adj (W.imagePoint a b l p.val.1) (W.imagePoint a b l p.val.2) ↔ _
      rw [(image_pair l p).1, (image_pair l p).2, ← hc p]
      exact decide_eq_true_iff.symm
    refine ⟨f,⟨fun _ => rfl, fun _ x y he => ⟨l,x,y,he,rfl,rfl⟩⟩,?_⟩
    intro x y u v he he' hx hy hs
    obtain ⟨ha,hb⟩ := Prod.mk.inj (mem_singleton.mp hs)
    exact (hm ⟨(x,y),he,ha,hb⟩).trans
      (hm ⟨(u,v),he',hx.symm.trans ha,hy.symm.trans hb⟩).symm
  refine ⟨X, inferInstance, W, id, fun _ =>
    ⟨Embedding.refl X,⟨fun _ => rfl,fun _ _ _ he => he⟩,?_⟩⟩
  intro x y _ _ he _ _ _ hs
  obtain ⟨ha,hb⟩ := Prod.mk.inj (mem_singleton.mp hs)
  exact (h ⟨⟨(x,y),he,ha,hb⟩⟩).elim

theorem focus [Finite I] [Finite X] (S : Finset (I × I)) : W.CanFocus S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨X,inferInstance,W,id,fun _ => ⟨Embedding.refl X,
      ⟨fun _ => rfl,fun _ _ _ he => he⟩,fun _ _ _ _ _ _ _ _ hs => (notMem_empty _ hs).elim⟩⟩
  | @insert p S _ ih =>
    obtain ⟨Y,_,U,hu,hu'⟩ := ih
    obtain ⟨Z,_,T,ht,ht'⟩ := U.focus_pair p.1 p.2
    refine ⟨Z,inferInstance,T,ht ∘ hu,fun G => ?_⟩
    obtain ⟨g,hg,hg'⟩ := ht' G
    obtain ⟨f,hf,hf'⟩ := hu' (G.comap g)
    refine ⟨f.trans g,hf.trans hg,?_⟩
    intro x y u v he he' hx hy hs
    rcases mem_insert.mp hs with h|h
    · exact hf.pull hg' he he' hx hy (mem_singleton.mpr h)
    · exact hf' he he' hx hy h

end Web
end Erdos61.Partite
