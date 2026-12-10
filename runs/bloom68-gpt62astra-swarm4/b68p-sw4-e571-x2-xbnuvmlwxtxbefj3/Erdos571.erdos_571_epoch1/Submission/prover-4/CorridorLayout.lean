import Submission.CorridorDefs

/-!
# Guarded subdivisions and layouts in a corridor core

Each related pair gets one length-`k` link, with its own `k-1` interior vertices.
The left guard is adjacent directly to the old left vertices, and likewise on the
right. All copies are ordinary, not induced.
-/

namespace Erdos571.Corridor

open Densification Finset Function SimpleGraph

variable {A B V : Type*} {k : ℕ} {R : A → B → Prop}
  {G : SimpleGraph V}

/-- Oriented edges, from the old left side to the old right side. -/
abbrev EdgeIdx (R : A → B → Prop) := {ab : A × B // R ab.1 ab.2}

/-- The two guards, the old vertices, and the private interior of every edge. -/
abbrev ModelVerts (k : ℕ) (R : A → B → Prop) := Bool ⊕ ((A ⊕ B) ⊕ (EdgeIdx R × Fin (k-1)))

namespace ModelVerts
abbrev hubL : ModelVerts k R := .inl false
abbrev hubR : ModelVerts k R := .inl true
abbrev left (a : A) : ModelVerts k R := .inr (.inl (.inl a))
abbrev right (b : B) : ModelVerts k R := .inr (.inl (.inr b))
abbrev middle (e : EdgeIdx R) (i : Fin (k-1)) : ModelVerts k R := .inr (.inr (e,i))
end ModelVerts

/-- An interior index in the full length-`k` sequence. -/
abbrev midIndex (i : Fin (k-1)) : Fin (k+1) := ⟨i.val+1, by have := i.isLt; omega⟩

/-- Vertex at position `i` of the ordered model path for `e`. -/
def pathVert (e : EdgeIdx R) (i : Fin (k+1)) : ModelVerts k R :=
  if h : i.val = 0 then .left e.val.1
  else if h' : i.val = k then .right e.val.2
  else .middle e ⟨i.val-1, by have := i.isLt; omega⟩

@[simp] theorem pathVert_zero (e : EdgeIdx R) : pathVert (k:=k) e 0 = .left e.val.1 := by
  simp [pathVert]

@[simp] theorem pathVert_last (hk : 1 ≤ k) (e : EdgeIdx R) :
    pathVert e (Fin.last k) = .right e.val.2 := by
  simp [pathVert, Nat.ne_of_gt hk]

@[simp] theorem pathVert_middle (e : EdgeIdx R) (i : Fin (k-1)) :
    pathVert e (midIndex i) = .middle e i := by
  have h := i.isLt
  have h' : i.val+1 ≠ k := by omega
  simp [pathVert, h']

/-- A single model path never identifies two positions (also at `k=1`). -/
theorem pathVert_injective (e : EdgeIdx R) : Injective (pathVert (k:=k) e) := by
  let pos : ModelVerts k R → ℕ
    | .inl _ | .inr (.inl (.inl _)) => 0
    | .inr (.inl (.inr _)) => k
    | .inr (.inr (_,i)) => i.val+1
  have hpos (i : Fin (k+1)) : pos (pathVert e i) = i.val := by
    unfold pathVert
    split <;> first | split | skip
    all_goals dsimp [pos, ModelVerts.left, ModelVerts.right, ModelVerts.middle]; omega
  intro i j hij
  exact Fin.ext ((hpos i).symm.trans ((congrArg pos hij).trans (hpos j)))

/-- The *only* forward generators of the model graph. -/
inductive GuardArc : ModelVerts k R → ModelVerts k R → Prop where
  | hubL (a : A) : GuardArc .hubL (.left a)
  | hubR (b : B) : GuardArc .hubR (.right b)
  | step (e : EdgeIdx R) (i : Fin k) : GuardArc (pathVert e i.castSucc) (pathVert e i.succ)

private theorem GuardArc.ne {v w : ModelVerts k R} (h : GuardArc v w) : v ≠ w := by
  cases h with
  | hubL _ => exact Sum.inl_ne_inr
  | hubR _ => exact Sum.inl_ne_inr
  | step e i =>
    intro he
    have hi := congrArg Fin.val (pathVert_injective e he)
    exact (Nat.ne_of_lt (Nat.lt_succ_self i.val)) hi

/-- The guarded length-`k` subdivision: no other edges, in particular no guard-guard edge. -/
def guardGraph (k : ℕ) (R : A → B → Prop) : SimpleGraph (ModelVerts k R) where
  Adj v w := GuardArc v w ∨ GuardArc w v
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ => fun h => h.elim (fun e => e.ne rfl) (fun e => e.ne rfl)⟩

theorem guardGraph_adj_iff {v w : ModelVerts k R} :
    (guardGraph k R).Adj v w ↔ GuardArc v w ∨ GuardArc w v := Iff.rfl

theorem guardGraph_hubL (a : A) : (guardGraph k R).Adj .hubL (.left a) := .inl (.hubL a)
theorem guardGraph_hubR (b : B) : (guardGraph k R).Adj .hubR (.right b) := .inl (.hubR b)
theorem guardGraph_step (e : EdgeIdx R) (i : Fin k) :
    (guardGraph k R).Adj (pathVert e i.castSucc) (pathVert e i.succ) := .inl (.step e i)

/-- Evaluate a tagged model vertex under a choice of guards, old vertices, and links. -/
def modelMap (u v : V) (left : A → V) (right : B → V) (link : EdgeIdx R → Seq V k) :
    ModelVerts k R → V
  | .inl false => u
  | .inl true => v
  | .inr (.inl (.inl a)) => left a
  | .inr (.inl (.inr b)) => right b
  | .inr (.inr (e,i)) => link e (midIndex i)

/-- A globally injective packing of all guard edges and length-`k` links. No
non-edge conditions are imposed on the host. -/
structure Layout (R : A → B → Prop) (G : SimpleGraph V) (k : ℕ) where
  hubL : V
  hubR : V
  left : A ↪ V
  right : B ↪ V
  link : EdgeIdx R → Seq V k
  start : ∀ e, link e 0 = left e.val.1
  finish : ∀ e, link e (Fin.last k) = right e.val.2
  walk : ∀ e, IsWalk G (link e)
  adj_hubL : ∀ a, G.Adj hubL (left a)
  adj_hubR : ∀ b, G.Adj hubR (right b)
  injective : Injective (modelMap hubL hubR left right link)

namespace Layout

/-- The single placement map certified injective by a layout. -/
abbrev place (L : Layout R G k) := modelMap L.hubL L.hubR L.left L.right L.link

@[simp] theorem place_pathVert (L : Layout R G k) (e : EdgeIdx R) (i : Fin (k+1)) :
    L.place (pathVert e i) = L.link e i := by
  by_cases h0 : i.val = 0
  · have he : i = 0 := Fin.ext h0
    rw [he, pathVert_zero]
    exact (L.start e).symm
  by_cases hk : i.val = k
  · have he : i = Fin.last k := Fin.ext hk
    have hk' : 1 ≤ k := by omega
    rw [he, pathVert_last hk']
    exact (L.finish e).symm
  · let j : Fin (k-1) := ⟨i.val-1, by have := i.isLt; omega⟩
    have he : i = midIndex j := Fin.ext (by dsimp [midIndex, j]; omega)
    rw [he, pathVert_middle]; rfl

private theorem map_arc (L : Layout R G k) {v w} (h : GuardArc v w) : G.Adj (L.place v) (L.place w) := by
  cases h with
  | hubL a => exact L.adj_hubL a
  | hubR b => exact L.adj_hubR b
  | step e i => simpa only [place_pathVert] using! L.walk e i

/-- The ordinary graph copy represented by a layout. -/
def toCopy (L : Layout R G k) : (guardGraph k R).Copy G :=
  ⟨⟨L.place, fun h => h.elim L.map_arc (fun e => (L.map_arc e).symm)⟩, L.injective⟩

theorem isContained (L : Layout R G k) : guardGraph k R ⊑ G := ⟨L.toCopy⟩

/-- Construct a layout from a single vertex injection preserving just the three
kinds of generating edges. This form needs no separate disjointness arguments. -/
def ofEmbedding (hk : 1 ≤ k) (f : ModelVerts k R ↪ V)
    (hl : ∀ a, G.Adj (f .hubL) (f (.left a))) (hr : ∀ b, G.Adj (f .hubR) (f (.right b)))
    (hw : ∀ e : EdgeIdx R, IsWalk G fun i : Fin (k+1) => f (pathVert e i)) : Layout R G k where
  hubL := f .hubL
  hubR := f .hubR
  left := ⟨fun a => f (.left a), fun _ _ h => by simpa using f.injective h⟩
  right := ⟨fun b => f (.right b), fun _ _ h => by simpa using f.injective h⟩
  link e i := f (pathVert e i)
  start e := congrArg f (pathVert_zero e)
  finish e := congrArg f (pathVert_last hk e)
  walk := hw
  adj_hubL := hl
  adj_hubR := hr
  injective := by
    convert f.injective using 1
    funext x
    rcases x with (b | ((a | b) | ⟨e,i⟩))
    · cases b <;> rfl
    · rfl
    · rfl
    · exact congrArg f (pathVert_middle e i)

/-- Equivalently one may supply a mathlib `Copy`. -/
def ofCopy (hk : 1 ≤ k) (f : (guardGraph k R).Copy G) : Layout R G k :=
  ofEmbedding hk f.toEmbedding (fun a => f.toHom.map_adj (guardGraph_hubL a))
    (fun b => f.toHom.map_adj (guardGraph_hubR b))
    (fun e i => f.toHom.map_adj (guardGraph_step e i))

theorem nonempty_iff_isContained (hk : 1 ≤ k) : Nonempty (Layout R G k) ↔ guardGraph k R ⊑ G :=
  ⟨fun ⟨L⟩ => L.isContained, fun ⟨f⟩ => ⟨ofCopy hk f⟩⟩

variable {X Y : Type*} {S : X → Y → Prop}

/-- Restrict a layout along a part-preserving injective relation map. -/
def restrict (L : Layout S G k) (f : A ↪ X) (g : B ↪ Y) (h : ∀ a b, R a b → S (f a) (g b)) :
    Layout R G k := by
  let edge : EdgeIdx R ↪ EdgeIdx S := (f.prodMap g).subtypeMap fun _ he => h _ _ he
  let map : ModelVerts k R ↪ ModelVerts k S := (Function.Embedding.refl Bool).sumMap ((f.sumMap g).sumMap
    (edge.prodMap (Function.Embedding.refl _)))
  refine {
    hubL := L.hubL, hubR := L.hubR, left := f.trans L.left, right := g.trans L.right
    link := fun e => L.link (edge e), start := fun e => L.start (edge e), finish := fun e => L.finish (edge e)
    walk := fun e => L.walk (edge e), adj_hubL := fun a => L.adj_hubL (f a), adj_hubR := fun b => L.adj_hubR (g b)
    injective := ?_ }
  convert L.injective.comp map.injective using 1
  funext v
  rcases v with ((_ | _) | ((_ | _) | ⟨_,_⟩)) <;> rfl

/-- Interchanging sides exchanges guards and reverses all `k`-edge links,
including their private middle coordinates. -/
def flip (L : Layout S G k) : Layout (swap S) G k := by
  let edge : EdgeIdx (swap S) ↪ EdgeIdx S := (Equiv.prodComm Y X).toEmbedding.subtypeMap fun _ he => he
  let map : ModelVerts k (swap S) ↪ ModelVerts k S := Equiv.boolNot.toEmbedding.sumMap <|
    (Equiv.sumComm Y X).toEmbedding.sumMap (edge.prodMap Fin.revPerm.toEmbedding)
  refine {
    hubL := L.hubR, hubR := L.hubL, left := L.right, right := L.left
    link := fun e i => L.link (edge e) i.rev
    start := fun e => by simpa only [Fin.rev_zero] using! L.finish (edge e)
    finish := fun e => by simpa only [Fin.rev_last] using! L.start (edge e)
    walk := fun e i => by simpa only [Fin.rev_castSucc, Fin.rev_succ] using! (L.walk (edge e) i.rev).symm
    adj_hubL := L.adj_hubR, adj_hubR := L.adj_hubL, injective := ?_ }
  convert L.injective.comp map.injective using 1
  funext v
  rcases v with ((_ | _) | ((_ | _) | ⟨e,i⟩)) <;> try rfl
  change L.link (edge e) (midIndex i).rev = L.link (edge e) (midIndex i.rev)
  apply congrArg (L.link _)
  apply Fin.ext
  simp only [Fin.val_rev, midIndex]
  have := i.isLt
  omega

/-- An ordinary connected relation-graph copy pulls back a layout. It need not
have been given with a specified (or even known) orientation. -/
theorem pullback_of_isContained (L : Layout S G k) (hc : (relGraph R).Connected)
    (h : relGraph R ⊑ relGraph S) : Nonempty (Layout R G k) := by
  rcases orientations_of_isContained hc h with ⟨f,g,hfg⟩ | ⟨f,g,hfg⟩
  · exact ⟨L.restrict f g hfg⟩
  · exact ⟨L.flip.restrict f g hfg⟩

end Layout

/-- Distinct roles separate all kinds of vertices. At one fixed middle role
one need only separate the edge labels. -/
theorem modelMap_injective_of_roles (hk : 1 ≤ k) (u v : V) (l : A ↪ V) (r : B ↪ V)
    (link : EdgeIdx R → Seq V k) (role : V → ℕ)
    (hu : role u = 0) (hv : role v = k+2)
    (hl : ∀ a, role (l a) = 1) (hr : ∀ b, role (r b) = k+1)
    (hm : ∀ e (i : Fin (k-1)), role (link e (midIndex i)) = i.val+2)
    (hs : ∀ e e' (i : Fin (k-1)), link e (midIndex i) = link e' (midIndex i) → e = e') :
    Injective (modelMap u v l r link) := by
  intro x y he
  have h := congrArg role he
  rcases x with ((_ | _) | ((a | b) | ⟨e,i⟩)) <;> rcases y with ((_ | _) | ((a' | b') | ⟨e',i'⟩)) <;>
    simp only [modelMap, hu, hv, hl, hr, hm, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at he h ⊢ <;>
    first | rfl | exact l.injective he | exact r.injective he | (exfalso; omega) | skip
  have h' : i = i' := Fin.ext (by omega)
  subst i'
  exact ⟨hs e e' i he, rfl⟩

variable [Fintype V]
namespace Core
variable (c : Core G k)

/-- Left and right endpoint sets include no isolated ambient vertices. -/
noncomputable def X : Finset V := open Classical in c.P.image atL
noncomputable def Y : Finset V := open Classical in c.P.image atR

/-- An underlying vertex pair supported by a path of the core. -/
def supports (x y : V) : Prop := ∃ p ∈ c.P, atL p = x ∧ atR p = y
abbrev auxRel (x : c.X) (y : c.Y) : Prop := c.supports x.val y.val
abbrev auxJ : SimpleGraph (c.X ⊕ c.Y) := relGraph c.auxRel

theorem adj_hubL (x : c.X) : G.Adj c.hubL x.val := by
  classical
  obtain ⟨p, hp, he⟩ := mem_image.mp x.prop
  rw [← he, ← (c.hubs p hp).1]
  exact c.walks p hp 0

theorem adj_hubR (y : c.Y) : G.Adj c.hubR y.val := by
  classical
  obtain ⟨p, hp, he⟩ := mem_image.mp y.prop
  rw [← he, ← (c.hubs p hp).2]
  exact (c.walks p hp (Fin.last (k+1))).symm

theorem card_X_le_degree [DecidableRel G.Adj] : c.X.card ≤ G.degree c.hubL :=
  card_le_card (t := G.neighborFinset c.hubL) fun x hx => (G.mem_neighborFinset ..).mpr (c.adj_hubL ⟨x,hx⟩)

theorem card_Y_le_degree [DecidableRel G.Adj] : c.Y.card ≤ G.degree c.hubR :=
  card_le_card (t := G.neighborFinset c.hubR) fun y hy => (G.mem_neighborFinset ..).mpr (c.adj_hubR ⟨y,hy⟩)

theorem card_auxVerts_le [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) :
    Fintype.card (c.X ⊕ c.Y) ≤ 2*D := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, two_mul]
  exact Nat.add_le_add (c.card_X_le_degree.trans (hD _)) (c.card_Y_le_degree.trans (hD _))

open scoped Classical in
/-- Each core path contributes exactly one undirected auxiliary edge. -/
theorem card_edgeFinset_auxJ : c.auxJ.edgeFinset.card = c.P.card := by
  classical
  rw [show c.auxJ = rectGraph c.supports c.X c.Y from rfl, card_edgeFinset_rectGraph, edges_eq_sum]
  let key (p : Seq V (k+2)) := (atL p, atR p)
  have he : ((c.X ×ˢ c.Y).filter (fun t => c.supports t.1 t.2)) = c.P.image key := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_product, mem_image]
    constructor
    · rintro ⟨_, p, hp, hx, hy⟩
      exact ⟨p,hp, Prod.ext hx hy⟩
    · rintro ⟨p, hp, he⟩
      obtain ⟨hx,hy⟩ := Prod.ext_iff.mp he
      exact ⟨⟨mem_image.mpr ⟨p,hp,hx⟩, mem_image.mpr ⟨p,hp,hy⟩⟩, p,hp,hx,hy⟩
  rw [← sum_product', ← card_filter, he]
  exact card_image_of_injOn fun p hp q hq h => c.unique_edge p hp q hq (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The entire auxiliary relation already has a layout: take the central `k`
edges of its witnessing paths, leaving the first and last edge as guard edges. -/
noncomputable def auxLayout (hk : 1 ≤ k) (hn : c.P.Nonempty) : Layout c.auxRel G k := by
  classical
  have support (e : EdgeIdx c.auxRel) : ∃ p ∈ c.P, atL p = e.val.1.val ∧ atR p = e.val.2.val := e.property
  choose p hp hl hr using support
  let pos (i : Fin (k+1)) : Fin (k+3) := ⟨i.val+1, by have := i.isLt; omega⟩
  let link (e : EdgeIdx c.auxRel) (i : Fin (k+1)) := p e (pos i)
  refine {
    hubL := c.hubL, hubR := c.hubR, left := Embedding.subtype _, right := Embedding.subtype _
    link := link, start := hl, finish := hr
    walk := fun e i => c.walks (p e) (hp e) ⟨i.val+1, by have := i.isLt; omega⟩
    adj_hubL := c.adj_hubL, adj_hubR := c.adj_hubR, injective := ?_ }
  apply modelMap_injective_of_roles hk _ _ _ _ _ (fun z => (c.role z).val)
  · obtain ⟨q,hq⟩ := hn
    rw [← (c.hubs q hq).1, c.roles q hq]; rfl
  · obtain ⟨q,hq⟩ := hn
    rw [← (c.hubs q hq).2, c.roles q hq]; rfl
  · intro x
    obtain ⟨q,hq,he⟩ := mem_image.mp x.property
    change (c.role x.val).val = 1
    rw [← he, atL, c.roles q hq]
  · intro y
    obtain ⟨q,hq,he⟩ := mem_image.mp y.property
    change (c.role y.val).val = k+1
    rw [← he, atR, c.roles q hq]
  · intro e i
    exact congrArg Fin.val (c.roles (p e) (hp e) (pos (midIndex i)))
  · intro e e' i he
    have hq := c.unique_middle (p e) (hp e) (p e') (hp e') (pos (midIndex i))
      (by dsimp [pos]; omega) (by have := i.isLt; dsimp [pos]; omega) he
    exact Subtype.ext (Prod.ext
      (Subtype.ext ((hl e).symm.trans ((congrArg atL hq).trans (hl e'))))
      (Subtype.ext ((hr e).symm.trans ((congrArg atR hq).trans (hr e')))))

/-- Lift any ordinary connected copy through the auxiliary graph. The two
orientations are dealt with by `Layout.restrict` and `Layout.flip`. -/
theorem layout_of_isContained (hk : 1 ≤ k) (hn : c.P.Nonempty) (hc : (relGraph R).Connected)
    (h : relGraph R ⊑ c.auxJ) : Nonempty (Layout R G k) :=
  (c.auxLayout hk hn).pullback_of_isContained hc h

/-- Convenience form for applying an ordinary extremal bound in the core. -/
theorem free_auxJ (hk : 1 ≤ k) (hn : c.P.Nonempty) (hc : (relGraph R).Connected)
    (hf : (guardGraph k R).Free G) : (relGraph R).Free c.auxJ := by
  intro h
  obtain ⟨L⟩ := c.layout_of_isContained hk hn hc h
  exact hf L.isContained

/-- The edge budget in a forbidden-guard host, on the actual auxiliary order. -/
theorem card_le_extremalNumber (hk : 1 ≤ k) (hn : c.P.Nonempty) (hc : (relGraph R).Connected)
    (hf : (guardGraph k R).Free G) : c.P.card ≤ extremalNumber (Fintype.card (c.X ⊕ c.Y)) (relGraph R) := by
  classical
  rw [← c.card_edgeFinset_auxJ]
  exact card_edgeFinset_le_extremalNumber (c.free_auxJ hk hn hc hf)

end Core
end Erdos571.Corridor
