import FormalConjecturesUtil

/-!
# Shared-frame W-packs with independently closable ends

`Point` and `Line` are definitionally the roles of `Erdos713.WPattern`; the
incidence `I` is a parameter (instantiate it with `WPattern.Inc`).  A private
index is zero-based: the endpoints are **8 and 9**, not 9 and 10.

`FoldedPoint c` removes exactly the B-role in each copy marked closed by `c`.
`FoldedInc` takes the union of incidences at identified points.  `Pack I R`
is its mask-free realization interface: the *only* possible point collision
is the two ends of one copy, all line labels are distinct, and positive
incidences are preserved.  The two host sorts may differ.

`Pack.reserve` injects the `s` clones of every original point role into a
`2*s`-sized fiber of its actual point. `Pack.exists_parcelEmbedding` does so
inside concrete disjoint parcels. These are role/allocation statements: they
neither build compiler anchors/markers nor make any table-counting assumption.
-/

namespace Erdos713.WClosed
open Function

abbrev Point (M : ℕ) := Unit ⊕ Fin M × Fin 10
abbrev Line (M : ℕ) := Fin 3 ⊕ Fin M × Fin 6

variable {M s : ℕ} {X Y V : Type*}

def endA (r : Fin M) : Point M := .inr (r, 8)
def endB (r : Fin M) : Point M := .inr (r, 9)

/-- The unordered pair of terminal roles in copy `r`. -/
def Ends (r : Fin M) (p q : Point M) : Prop :=
  (p = endA r ∧ q = endB r) ∨ (p = endB r ∧ q = endA r)

/-- Private roles in different copies never collide; even in the same copy
only the terminal pair may collide. This also separates the shared origin. -/
def OnlyEnds (f : Point M → X) : Prop :=
  ∀ ⦃p q⦄, f p = f q → p = q ∨ ∃ r, Ends r p q

/-- In a closed copy, the private index 9 is represented by index 8. -/
private def foldIx : (b : Bool) → Fin 10 → Fin (if b then 9 else 10)
  | false, i => i
  | true, i => ⟨min i.val 8, by change min i.val 8 < 9; omega⟩

private def reprIx : (b : Bool) → Fin (if b then 9 else 10) → Fin 10
  | false, i => i
  | true, i => i.castLE (by decide : 9 ≤ 10)

private theorem foldIx_eq_iff : ∀ (b : Bool) (i j : Fin 10),
    foldIx b i = foldIx b j ↔
      i = j ∨ b = true ∧ ((i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8)) := by decide

private theorem foldIx_reprIx : ∀ (b : Bool) (i : Fin (if b then 9 else 10)),
    foldIx b (reprIx b i) = i := by decide

/-- The quotient has one origin and nine or ten private points per copy. The
three shared axes and six private lines per copy remain the unmodified `Line M`. -/
abbrev FoldedPoint (c : Fin M → Bool) :=
  Unit ⊕ (r : Fin M) × Fin (if c r then 9 else 10)

def fold (c : Fin M → Bool) : Point M → FoldedPoint c
  | .inl o => .inl o
  | .inr (r, i) => .inr ⟨r, foldIx (c r) i⟩

def repr (c : Fin M → Bool) : FoldedPoint c → Point M
  | .inl o => .inl o
  | .inr ⟨r, i⟩ => .inr (r, reprIx (c r) i)

@[simp] theorem fold_repr (c : Fin M → Bool) (u : FoldedPoint c) :
    fold c (repr c u) = u := by
  rcases u with o | ⟨r, i⟩
  · rfl
  · simp [fold, repr, foldIx_reprIx]

theorem fold_surjective (c : Fin M → Bool) : Surjective (fold c) :=
  fun u => ⟨repr c u, fold_repr c u⟩

theorem fold_eq_fold_iff (c : Fin M → Bool) (p q : Point M) :
    fold c p = fold c q ↔ p = q ∨ ∃ r, c r = true ∧ Ends r p q := by
  constructor
  · intro h
    rcases p with o | ⟨r,i⟩ <;> rcases q with u | ⟨t,j⟩
    · exact Or.inl (congrArg Sum.inl (Subsingleton.elim _ _))
    · cases h
    · cases h
    · have h' := Sum.inr.inj h
      obtain rfl : r = t := congrArg Sigma.fst h'
      rcases (foldIx_eq_iff (c r) i j).1 (sigma_mk_injective (i := r) h') with hij | ⟨hc, hdir⟩
      · subst j; exact Or.inl rfl
      · right; refine ⟨r, hc, ?_⟩
        rcases hdir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  · rintro (rfl | ⟨r, hc, he⟩)
    · rfl
    · have e : fold c (endA r) = fold c (endB r) :=
        congrArg (fun k => (Sum.inr ⟨r,k⟩ : FoldedPoint c)) <|
          (foldIx_eq_iff (c r) 8 9).2 (Or.inr ⟨hc, Or.inl ⟨rfl, rfl⟩⟩)
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e
      · exact e.symm

@[simp] theorem fold_ends_eq_iff (c : Fin M → Bool) (r : Fin M) :
    fold c (endA r) = fold c (endB r) ↔ c r = true := by
  constructor
  · intro h
    have hh := (foldIx_eq_iff (c r) 8 9).1 (sigma_mk_injective (i := r) (Sum.inr.inj h))
    exact hh.elim (fun e => False.elim ((by decide : (8 : Fin 10) ≠ 9) e)) And.left
  · intro hc
    exact (fold_eq_fold_iff c _ _).2 <| Or.inr ⟨r, hc, Or.inl ⟨rfl, rfl⟩⟩

theorem card_foldedPoint (c : Fin M → Bool) :
    Fintype.card (FoldedPoint c) = 1 + ∑ r, (if c r then 9 else 10 : ℕ) := by
  simp [FoldedPoint, Fintype.card_sigma]

/-- Quotient incidence is existential, not induced: a merged end retains
both of the old private transversals. -/
def FoldedInc (c : Fin M → Bool) (I : Point M → Line M → Prop)
    (u : FoldedPoint c) (l : Line M) : Prop := ∃ p, fold c p = u ∧ I p l

/-- A concrete representation in a two-sorted incidence relation. All
non-frame line roles are private and distinct, including across copies. -/
structure Pack (I : Point M → Line M → Prop) (R : X → Y → Prop) where
  point : Point M → X
  line : Line M ↪ Y
  onlyEnds : OnlyEnds point
  map_inc : ∀ p l, I p l → R (point p) (line l)

variable {I : Point M → Line M → Prop} {R : X → Y → Prop}

/-- Realizing the explicit quotient realizes a mixed pack of the original roles. -/
def Pack.ofFolded (c : Fin M → Bool) (P : FoldedPoint c ↪ X) (L : Line M ↪ Y)
    (h : ∀ u l, FoldedInc c I u l → R (P u) (L l)) : Pack I R where
  point p := P (fold c p)
  line := L
  onlyEnds := by
    intro p q hpq
    rcases (fold_eq_fold_iff c p q).1 (P.injective hpq) with e | ⟨r, _, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨r, e⟩
  map_inc p l hp := h _ _ ⟨p, rfl, hp⟩

namespace Pack
variable (E : Pack I R)

/-- The mask is determined by the realization, not chosen uniformly for the pack. -/
noncomputable def closed (r : Fin M) : Bool :=
  @decide (E.point (endA r) = E.point (endB r)) (Classical.propDecidable _)

@[simp] theorem closed_iff (r : Fin M) :
    E.closed r = true ↔ E.point (endA r) = E.point (endB r) := by
  classical simp [closed]

theorem point_eq_iff (p q : Point M) :
    E.point p = E.point q ↔ fold E.closed p = fold E.closed q := by
  rw [fold_eq_fold_iff]
  constructor
  · intro h
    rcases E.onlyEnds h with hpq | ⟨r, he⟩
    · exact Or.inl hpq
    · right; refine ⟨r, (E.closed_iff r).2 ?_, he⟩
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · exact h.symm
  · rintro (rfl | ⟨r, hc, he⟩)
    · rfl
    · rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (E.closed_iff r).1 hc
      · exact ((E.closed_iff r).1 hc).symm

/-- All point images of the actual quotient are distinct. -/
noncomputable def foldedPoint : FoldedPoint E.closed ↪ X where
  toFun u := E.point (repr E.closed u)
  inj' := by
    intro u v h
    simpa using (E.point_eq_iff _ _).1 h

@[simp] theorem foldedPoint_fold (p : Point M) : E.foldedPoint (fold E.closed p) = E.point p :=
  (E.point_eq_iff _ _).2 (fold_repr _ _)

theorem map_foldedInc {u l} (h : FoldedInc E.closed I u l) : R (E.foldedPoint u) (E.line l) := by
  rcases h with ⟨p, rfl, h⟩
  simpa using E.map_inc p l h
end Pack

/-- The second band is used only for B in an actually closed copy. -/
def second (c : Fin M → Bool) : Point M → Bool
  | .inl _ => false
  | .inr (r, i) => if i = 9 then c r else false

@[simp] theorem second_A (c : Fin M → Bool) (r : Fin M) : second c (endA r) = false := by
  simp [endA, second]
@[simp] theorem second_B (c : Fin M → Bool) (r : Fin M) : second c (endB r) = c r := by
  simp [endB, second]

/-- Splitting closed B into the second band restores every original role. -/
def splitFold (c : Fin M → Bool) : Point M ↪ FoldedPoint c × Bool where
  toFun p := (fold c p, second c p)
  inj' := by
    intro p q h
    rcases (fold_eq_fold_iff c p q).1 (congrArg Prod.fst h) with e | ⟨r, hc, he⟩
    · exact e
    · have hh : second c p = second c q := congrArg Prod.snd h
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hc] at hh

/-- The same split with actual point images in the first coordinate. -/
noncomputable def Pack.split (E : Pack I R) : Point M ↪ X × Bool where
  toFun p := (E.point p, second E.closed p)
  inj' := fun {p q} h => (splitFold E.closed).injective (Prod.ext
    ((E.point_eq_iff p q).1 (congrArg (fun z : X × Bool => z.1) h))
    (congrArg (fun z : X × Bool => z.2) h))

/-- Lower and upper contiguous `s`-blocks. -/
def band (b : Bool) (i : Fin s) : Fin (2*s) :=
  ⟨if b then s+i.val else i.val, by cases b <;> simp <;> omega⟩

theorem band_injective (s : ℕ) : Injective (fun z : Bool × Fin s => band z.1 z.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp [band, Fin.ext_iff] at hv ⊢ <;> omega

/-- Generic amplification, equally applicable to either sort of an incidence
relation. No arithmetic choice or ordering of roles is hidden here. -/
def amplify {P Q : Type*} (e : P ↪ Q × Bool) (s : ℕ) : (P × Fin s) ↪ Q × Fin (2*s) where
  toFun z := ((e z.1).1, band (e z.1).2 z.2)
  inj' := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    have hh := band_injective s (a₁ := ((e p).2,i)) (a₂ := ((e q).2,j)) (congrArg Prod.snd h)
    have he1 : (e p).1 = (e q).1 := congrArg (fun z : Q × Fin (2*s) => z.1) h
    have he2 : (e p).2 = (e q).2 := congrArg (fun z : Bool × Fin s => z.1) hh
    exact Prod.ext (e.injective (Prod.ext he1 he2)) (congrArg (fun z : Bool × Fin s => z.2) hh)

noncomputable def Pack.reserve (E : Pack I R) (s : ℕ) : (Point M × Fin s) ↪ X × Fin (2*s) :=
  amplify E.split s

@[simp] theorem Pack.reserve_fst (E : Pack I R) (z : Point M × Fin s) :
    (E.reserve s z).1 = E.point z.1 := rfl

@[simp] theorem Pack.reserve_snd (E : Pack I R) (z : Point M × Fin s) :
    (E.reserve s z).2 = band (second E.closed z.1) z.2 := rfl

/-- Realize fiber indices inside disjoint finite parcels, requiring hypotheses
only at used roots. Crucially each enumeration is chosen once per *root*, not
once per copy/role (two independent enumerations could alias on a closed end). -/
theorem exists_embedInParcels {P Q V : Type*} {k : ℕ} (e : P ↪ Q × Fin k)
    (S : Q → Finset V) (cap : ∀ a, k ≤ (S (e a).1).card)
    (sep : ∀ a b, (e a).1 ≠ (e b).1 → Disjoint (S (e a).1) (S (e b).1)) :
    ∃ f : P ↪ V, ∀ a, f a ∈ S (e a).1 := by
  classical
  let root (a : P) : Set.range (fun z => (e z).1) := ⟨(e a).1, a, rfl⟩
  let enum (u : Set.range (fun z => (e z).1)) : Fin k ↪ ↥(S u.1) :=
    Classical.choice <| Embedding.nonempty_iff_card_le.2 (by
      obtain ⟨a,ha⟩ := u.2
      simpa [← ha] using cap a)
  let f (a : P) : V := (enum (root a) (e a).2).1
  have mem (a : P) : f a ∈ S (e a).1 := (enum (root a) (e a).2).2
  refine ⟨⟨f, ?_⟩, mem⟩
  intro a b h
  have hr : (e a).1 = (e b).1 := by
    by_contra hn
    exact Finset.disjoint_left.1 (sep a b hn) (mem a) (h.symm ▸ mem b)
  apply e.injective
  refine Prod.ext hr ?_
  have he : root a = root b := Subtype.ext hr
  dsimp only [f] at h
  rw [he] at h
  exact (enum _).injective (Subtype.ext h)

theorem Pack.exists_parcelEmbedding (E : Pack I R) (s : ℕ) (S : X → Finset V)
    (cap : ∀ p, 2*s ≤ (S (E.point p)).card)
    (sep : ∀ p q, E.point p ≠ E.point q → Disjoint (S (E.point p)) (S (E.point q))) :
    ∃ f : (Point M × Fin s) ↪ V, ∀ z, f z ∈ S (E.point z.1) :=
  exists_embedInParcels (E.reserve s) S (fun z => cap z.1) (fun z w => sep z.1 w.1)

/-- A convenient capacity interface for consumers phrased using raw fiber
cardinalities rather than a closed-copy mask. -/
theorem Pack.card_point_fiber_le_two (E : Pack I R) (u : X) :
    Nat.card {p : Point M // E.point p = u} ≤ 2 := by
  classical
  let f (p : {p : Point M // E.point p = u}) := second E.closed p.1
  have hf : Injective f := by
    intro p q h
    exact Subtype.ext <| E.split.injective <| Prod.ext (p.2.trans q.2.symm) h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using Fintype.card_le_of_injective f hf

/-- `Bool × Fin m` (the compiler's indexing convention) embeds in `Fin (2*m)`;
compose this on the second coordinate before using a `reserve` or parcel map. -/
def bandEmbedding (m : ℕ) : (Bool × Fin m) ↪ Fin (2*m) := ⟨_, band_injective m⟩

/-- A positive incidence relation as a simple graph on tagged, disjoint sorts. -/
def incidenceGraph {P L : Type*} (T : P → L → Prop) : SimpleGraph (P ⊕ L) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => T p l
    | _, _ => False
  symm := ⟨by rintro (p | l) (q | k) h <;> exact h⟩
  loopless := ⟨by rintro (p | l) h <;> exact h⟩

/-- The bare `s`-fold point-amplification of the pattern has a genuine
(non-induced) graph copy when its realized points have `2*s` twin fibers.
Line roles are *not* amplified. There are no marker/anchor vertices here. -/
noncomputable def Pack.incidenceCopy (E : Pack I R) (s : ℕ) :
    SimpleGraph.Copy (incidenceGraph fun (z : Point M × Fin s) l => I z.1 l)
      (incidenceGraph fun (z : X × Fin (2*s)) y => R z.1 y) where
  toHom := {
    toFun := Sum.map (E.reserve s) E.line
    map_rel' := by
      rintro (z | l) (w | k) h
      · exact h.elim
      · exact E.map_inc z.1 k h
      · exact E.map_inc w.1 l h
      · exact h.elim }
  injective' := (E.reserve s).injective.sumMap E.line.injective

/-- To erase the sort tags into one ordinary host, line *vertices* must
avoid all used *parcels*, not only the parcel roots. This is exactly what
the red/blue extraction ensures. No adjacency of auxiliary roles is asserted. -/
theorem Pack.exists_disjointRoles {R' : X → V → Prop} (E : Pack I R') (s : ℕ)
    (S : X → Finset V) (cap : ∀ p, 2*s ≤ (S (E.point p)).card)
    (sep : ∀ p q, E.point p ≠ E.point q → Disjoint (S (E.point p)) (S (E.point q)))
    (apart : ∀ p l, E.line l ∉ S (E.point p)) :
    ∃ f : ((Point M × Fin s) ⊕ Line M) ↪ V,
      (∀ z, f (.inl z) ∈ S (E.point z.1)) ∧ ∀ l, f (.inr l) = E.line l := by
  obtain ⟨P, hP⟩ := E.exists_parcelEmbedding s S cap sep
  refine ⟨⟨Sum.elim P E.line, P.injective.sumElim E.line.injective ?_⟩, hP, fun _ => rfl⟩
  intro z l h
  exact apart z.1 l (h ▸ hP z)

end Erdos713.WClosed
