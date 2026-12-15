import Submission.Partite
import Submission.Sampling

/-!
# A two-stage Ramsey reduction to a graph and its square

Given `H`, find a finite graph `F` such that every graph between `F` and its square
contains an induced copy of `H`. First build a Ramsey object for two templates, then
repeat with parts indexed by that object so as to rule out unwanted two-step paths.
-/

namespace Erdos61
namespace Partite
open Ink Finset Function

variable {V I X Y : Type} (H : SimpleGraph V)

/-- When `b` is true, mark edges and fix the nonedges. Otherwise do the opposite. -/
noncomputable def tag (b : Bool) (x y : V) : Ink := by
  classical
  exact if H.Adj x y then if b then mark else red else if b then blue else mark

lemma tag_symm (b : Bool) (x y : V) : tag H b x y = tag H b y x := by
  classical
  simp only [tag,H.adj_comm]

/-- Any graph coloring the marked pairs has the desired pattern in one template. -/
def Wins (W : Web I X) : Prop :=
  ∀ G : SimpleGraph X, ∃ (b : Bool) (f : V ↪ X), ∀ x y, x ≠ y →
    W.E (tag H b x y) (f x) (f y) ∧ (tag H b x y = mark → (G.Adj (f x) (f y) ↔ b = true))

abbrev Templates (P : Bool → (V ↪ I) → Prop) := {p : Bool × (V ↪ I) // P p.1 p.2}

/-- Disjoint union of templates, with parts given by the embedding in each index. -/
noncomputable def seed (P : Bool → (V ↪ I) → Prop) : Web I (Templates P × V) where
  part p := p.1.val.2 p.2
  E c p q := p.1 = q.1 ∧ p.2 ≠ q.2 ∧ c = tag H p.1.val.1 p.2 q.2
  flip := by
    rintro c ⟨i,x⟩ ⟨j,y⟩ ⟨h,hn,he⟩
    change i = j at h
    subst j
    exact ⟨rfl,hn.symm,he.trans (tag_symm H _ x y)⟩
  sep := by
    rintro c ⟨i,x⟩ ⟨j,y⟩ ⟨h,hn,_⟩
    change i = j at h
    subst j
    exact i.val.2.injective.ne hn
  uniq := fun h1 h2 => h1.2.2.trans h2.2.2.symm

lemma seed_distant (P : Bool → (V ↪ I) → Prop) : (seed H P).Distant := by
  classical
  rintro x y z ⟨_,_,hb⟩ ⟨_,_,hr⟩ _
  cases t : x.1.val.1 <;> simp [tag,t] at hb hr <;> split at * <;> simp_all

def Web.shadow (W : Web I X) (G : SimpleGraph X) : SimpleGraph I where
  Adj a b := ∃ x y, W.E mark x y ∧ W.part x = a ∧ W.part y = b ∧ G.Adj x y
  symm := ⟨by
    rintro a b ⟨x,y,h,hx,hy,e⟩
    exact ⟨y,x,W.flip h,hy,hx,e.symm⟩⟩
  loopless := ⟨by
    rintro a ⟨x,y,h,hx,hy,_⟩
    exact W.sep h (hx.trans hy.symm)⟩

lemma Web.adj_shadow [Fintype I] (W : Web I X) {G : SimpleGraph X}
    (hc : W.Canonical G univ) {x y : X} (h : W.E mark x y) :
    G.Adj x y ↔ (W.shadow G).Adj (W.part x) (W.part y) := by
  refine ⟨fun e => ⟨x,y,h,rfl,rfl,e⟩,?_⟩
  rintro ⟨u,v,h',hu,hv,e⟩
  exact (hc h' h hu hv (mem_univ _)).mp e

lemma focus_seed [Fintype I] [Finite V] (P : Bool → (V ↪ I) → Prop)
    (hw : ∀ C : SimpleGraph I, ∃ (b : Bool) (f : V ↪ I), P b f ∧
      ∀ x y, x ≠ y → tag H b x y = mark → (C.Adj (f x) (f y) ↔ b = true)) :
    ∃ (Y : Type) (_ : Finite Y) (U : Web I Y), Wins H U ∧ ((seed H P).Strong → U.Strong) := by
  classical
  let W := seed H P
  obtain ⟨Y,hY,U,hu,hc⟩ := W.focus univ
  refine ⟨Y,hY,U,?_,hu⟩
  intro G
  obtain ⟨e,he,he'⟩ := hc G
  obtain ⟨b,f,hp,hf⟩ := hw (W.shadow (G.comap e))
  let t : Templates P := ⟨(b,f),hp⟩
  let g : V ↪ Templates P × V := ⟨fun x => (t,x), fun _ _ h => (Prod.mk.inj h).2⟩
  refine ⟨b,g.trans e,?_⟩
  intro x y hxy
  have h : W.E (tag H b x y) (g x) (g y) := ⟨rfl,hxy,rfl⟩
  refine ⟨he.edge h,fun hm => ?_⟩
  rw [hm] at h
  exact (W.adj_shadow he' h).trans (hf x y hxy hm)

lemma homogeneous [Fintype V] [Fintype I]
    (hn : (Fintype.card V + 2) ^ Fintype.card V ≤ Fintype.card I) (G : SimpleGraph I) :
    ∃ (b : Bool) (f : V ↪ I), ∀ x y, x ≠ y → (G.Adj (f x) (f y) ↔ b = true) := by
  by_cases ha : Fintype.card V ≤ G.indepNum
  · obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := V) (β := s) (by simpa [hs.card_eq])
    let g := f.trans (Embedding.subtype (· ∈ s))
    refine ⟨false,g, fun x y h => ⟨fun e => ?_, by simp⟩⟩
    exact (hs.isIndepSet (f x).property (f y).property (g.injective.ne h) e).elim
  obtain ⟨s,_,hs⟩ := ramsey_clique G (Fintype.card V) univ (by
    rw [card_univ]
    exact (Nat.pow_le_pow_left (by omega) _).trans hn)
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := V) (β := s) (by simp [hs.card_eq])
  let g := f.trans (Embedding.subtype (· ∈ s))
  exact ⟨true,g,fun x y h => ⟨fun _ => rfl,
    fun _ => hs.isClique (f x).property (f y).property (g.injective.ne h)⟩⟩

lemma first_stage [Fintype V] :
    ∃ (I X : Type) (_ : Finite X) (W : Web I X), Wins H W := by
  let I := Fin ((Fintype.card V + 2) ^ Fintype.card V)
  have hn : (Fintype.card V + 2) ^ Fintype.card V ≤ Fintype.card I := by simp [I]
  obtain ⟨X,hX,W,hW,_⟩ := focus_seed (I := I) H (fun _ _ => True) (by
    intro C
    obtain ⟨b,f,hf⟩ := homogeneous hn C
    exact ⟨b,f,trivial,fun x y h _ => hf x y h⟩)
  exact ⟨I,X,hX,W,hW⟩

theorem second_stage [Fintype V] :
    ∃ (I X : Type) (_ : Finite X) (W : Web I X), Wins H W ∧ W.Distant := by
  classical
  obtain ⟨I,X,hX,W,hw⟩ := first_stage H
  let _ := Fintype.ofFinite X
  let P (b : Bool) (f : V ↪ X) := ∀ x y, x ≠ y → W.E (tag H b x y) (f x) (f y)
  have hA : (seed H P).Aligned := by
    rintro c d x y u v ⟨h1,hx,hc⟩ ⟨h2,hu,hd⟩ he he'
    change x.1.val.2 x.2 = u.1.val.2 u.2 at he
    change y.1.val.2 y.2 = v.1.val.2 v.2 at he'
    rw [← h1,← h2] at he'
    have e := x.1.property x.2 y.2 hx
    rw [← hc,he,he'] at e
    exact (W.uniq e (u.1.property u.2 v.2 hu)).trans hd.symm
  obtain ⟨Y,hY,U,hU,hs⟩ := focus_seed H P (by
    intro C
    obtain ⟨b,f,hf⟩ := hw C
    exact ⟨b,f, fun x y h => (hf x y h).1,fun x y h => (hf x y h).2⟩)
  exact ⟨X,Y,hY,U,hU,(hs ⟨hA,seed_distant H P⟩).2⟩

def Web.redGraph (W : Web I X) : SimpleGraph X where
  Adj := W.E red
  symm := ⟨fun _ _ h => W.flip h⟩
  loopless := ⟨fun _ h => W.sep h rfl⟩

lemma Wins.embed {W : Web I X} (hw : Wins H W) (G : SimpleGraph X)
    (hr : ∀ x y, W.E red x y → G.Adj x y)
    (hb : ∀ x y, W.E blue x y → ¬G.Adj x y) : ∃ f : V ↪ X, H = G.comap f := by
  classical
  obtain ⟨b,f,hf⟩ := hw G
  refine ⟨f,?_⟩
  ext x y
  by_cases h : x = y
  · simp [h]
  obtain ⟨h1,h2⟩ := hf x y h
  change H.Adj x y ↔ G.Adj (f x) (f y)
  cases b <;> by_cases he : H.Adj x y <;> simp [tag,he] at h1 h2 ⊢
  · exact hr _ _ h1
  · exact h2
  · exact h2
  · exact hb _ _ h1

end Partite

/-- A placement preserves all edges, and does not introduce edges between
nonadjacent vertices having no common neighbor. -/
def Placement {X Y : Type*} (F : SimpleGraph X) (G : SimpleGraph Y) (u : X ↪ Y) : Prop :=
  (∀ x y, F.Adj x y → G.Adj (u x) (u y)) ∧
  (∀ x y, G.Adj (u x) (u y) → F.Adj x y ∨ ∃ z, F.Adj x z ∧ F.Adj z y)

/-- Every finite graph `H` is forced as an induced subgraph by all placements
of a suitable finite graph `F`. -/
theorem sandwich_ramsey {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ (X : Type) (_ : Finite X) (F : SimpleGraph X),
      ∀ {Y : Type} (G : SimpleGraph Y) (u : X ↪ Y), Placement F G u → ∃ f : V ↪ Y, H = G.comap f := by
  let e := Fintype.equivFin V
  obtain ⟨I,X,hX,W,hw,hd⟩ := Partite.second_stage (H.comap e.symm)
  refine ⟨X,hX,W.redGraph,?_⟩
  intro Y G u hu
  have hb : ∀ x y, W.E .blue x y → ¬(G.comap u).Adj x y := by
    intro x y he h
    rcases hu.2 x y h with hr|⟨z,hz,hz'⟩
    · cases W.uniq he hr
    · exact hd he hz hz'
  obtain ⟨f,hf⟩ := Partite.Wins.embed _ hw (G.comap u) hu.1 hb
  refine ⟨(e.toEmbedding.trans f).trans u,?_⟩
  have he := congrArg (fun K => SimpleGraph.comap e K) hf
  have hid : (H.comap e.symm).comap e = H := by ext x y; simp
  exact hid.symm.trans he

/-- The finite bound for all graphs is equivalent to a bound with only
placement as a conclusion. -/
theorem finiteBound_iff_placements :
    (∀ {V : Type} [Fintype V] (H : SimpleGraph V), FiniteBound H) ↔
    (∀ {X : Type} [Finite X] (F : SimpleGraph X), ∃ d : ℕ, 0 < d ∧
      ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n), homSize G ^ d < n →
        ∃ u : X ↪ Fin n, Placement F G u) := by
  constructor
  · intro h X _ F
    let _ := Fintype.ofFinite X
    obtain ⟨d,hd,hd'⟩ := h F
    refine ⟨d,hd,?_⟩
    intro n hn G hG
    obtain ⟨u,rfl⟩ := by_contra fun t => (not_lt_of_ge (hd' n hn G t)) hG
    exact ⟨u,fun _ _ he => he,fun _ _ he => Or.inl he⟩
  · intro h V _ H
    obtain ⟨X,_,F,hF⟩ := sandwich_ramsey H
    obtain ⟨d,hd,hd'⟩ := h F
    refine ⟨d,hd,?_⟩
    intro n hn G hG
    by_contra! ht
    obtain ⟨u,hu⟩ := hd' n hn G ht
    exact hG (hF G u hu)

end Erdos61
