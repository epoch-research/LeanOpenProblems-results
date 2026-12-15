import Submission.Basic

/-!
# Bipartite tiles

A tile has a set of root vertices, which are identified across copies, and free vertices,
which are different in every copy. Its power is obtained by taking `p` copies in this way.
We index the edges explicitly. Their ordering doesn't matter, but it will be useful to
have a specified start and end of each subdivision path.
-/

open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Erdos571

/-- Equality up to reversing a pair. -/
def Same {V : Type} (x y a b : V) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem Same.map {V W : Type} {x y a b : V} (f : V → W) (h : Same x y a b) :
    Same (f x) (f y) (f a) (f b) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem Same.of_map {V W : Type} {x y a b : V} {f : V → W} (hf : Injective f)
    (h : Same (f x) (f y) (f a) (f b)) : Same x y a b := by
  simpa only [Same, hf.eq_iff] using h

structure Tile where
  R : Type
  F : Type
  E : Type
  [rfin : Fintype R]
  [ffin : Fintype F]
  [efin : Fintype E]
  root : R
  u : E → R ⊕ F
  v : E → R ⊕ F
  side : R ⊕ F → Bool
  cross : ∀ e, side (u e) ≠ side (v e)
  free : ∀ e, ∃ z, u e = .inr z ∨ v e = .inr z
  uniq : ∀ e e', Same (u e) (v e) (u e') (v e') → e = e'
  /-- Connectivity, in a form suitable for comparing two bipartitions. -/
  rigid : ∀ c : R ⊕ F → Bool, (∀ e, c (u e) = c (v e)) → ∀ x y, c x = c y

attribute [instance] Tile.rfin Tile.ffin Tile.efin

namespace Tile

abbrev a (P : Tile) := Fintype.card P.F
abbrev b (P : Tile) := Fintype.card P.E
abbrev Vert (P : Tile) (p : ℕ) := P.R ⊕ (P.F × Fin p)
abbrev Edge (P : Tile) (p : ℕ) := P.E × Fin p

variable (P : Tile) {p : ℕ}

/-- Include a single copy. -/
def inc (i : Fin p) : P.R ⊕ P.F → P.Vert p
  | .inl r => .inl r
  | .inr z => .inr (z, i)

def forget : P.Vert p → P.R ⊕ P.F
  | .inl r => .inl r
  | .inr (z, _) => .inr z

@[simp] theorem forget_inc (i : Fin p) (x : P.R ⊕ P.F) : P.forget (P.inc i x) = x := by
  cases x <;> rfl

theorem inc_inj (i : Fin p) : Injective (P.inc i) :=
  LeftInverse.injective (P.forget_inc i)

def src (e : P.Edge p) := P.inc e.2 (P.u e.1)
def dst (e : P.Edge p) := P.inc e.2 (P.v e.1)
def color (x : P.Vert p) := P.side (P.forget x)

theorem diff (e : P.Edge p) : P.color (P.src e) ≠ P.color (P.dst e) := by
  simpa only [color, src, dst, forget_inc] using P.cross e.1

theorem sep (e : P.Edge p) : P.src e ≠ P.dst e := fun h => P.diff e (congrArg _ h)

theorem edge_uniq (d d' : P.Edge p)
    (h : Same (P.src d) (P.dst d) (P.src d') (P.dst d')) : d = d' := by
  obtain ⟨e,i⟩ := d
  obtain ⟨e',i'⟩ := d'
  have he : e = e' := P.uniq _ _ (by
    simpa only [src, dst, forget_inc] using h.map P.forget)
  subst e'
  change Same (P.inc i (P.u e)) (P.inc i (P.v e)) (P.inc i' (P.u e)) (P.inc i' (P.v e)) at h
  rcases h with ⟨hu,hv⟩ | ⟨hu,_⟩
  · obtain ⟨z,hz|hz⟩ := P.free e
    · rw [hz] at hu
      exact Prod.ext rfl (by simpa [inc] using hu)
    · rw [hz] at hv
      exact Prod.ext rfl (by simpa [inc] using hv)
  · exact (P.cross e (congrArg _ (by simpa using congrArg P.forget hu))).elim

/-- The graph power. -/
def graph (p : ℕ) : SimpleGraph (P.Vert p) where
  Adj x y := ∃ e, Same x y (P.src e) (P.dst e)
  symm := ⟨by
    rintro x y ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨e, .inr ⟨rfl,rfl⟩⟩
    · exact ⟨e, .inl ⟨rfl,rfl⟩⟩⟩
  loopless := ⟨by
    rintro x ⟨e,⟨h,g⟩|⟨h,g⟩⟩
    · exact P.sep e (h.symm.trans g)
    · exact P.sep e (g.symm.trans h)⟩

theorem adj (e : P.Edge p) : (P.graph p).Adj (P.src e) (P.dst e) :=
  ⟨e, .inl ⟨rfl,rfl⟩⟩

theorem bip (p : ℕ) : (P.graph p).IsBipartite := by
  let f : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨Coloring.mk (fun x => f (P.color x)) ?_⟩
  rintro x y ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact fun h => P.diff e (f.injective h)
  · exact fun h => P.diff e (f.injective h.symm)

/-- When a power is in a bipartite host, the side assignment agrees up to swapping. -/
theorem color_match (hp : 0 < p) (c : P.Vert p → Bool) (hc : ∀ e : P.Edge p, c (P.src e) ≠ c (P.dst e)) :
    ∃ σ : Bool → Bool, Injective σ ∧ ∀ x, c x = σ (P.color x) := by
  let f (x : P.Vert p) := xor (c x) (P.color x)
  let u : P.Vert p := .inl P.root
  have same (e : P.Edge p) : f (P.src e) = f (P.dst e) := by
    unfold f
    rw [Bool.eq_not_of_ne (hc e), Bool.eq_not_of_ne (P.diff e)]
    cases c (P.dst e) <;> cases P.color (P.dst e) <;> rfl
  have const (i : Fin p) (z : P.R ⊕ P.F) : f (P.inc i z) = f u :=
    P.rigid (f ∘ P.inc i) (fun e => same (e,i)) z (.inl P.root)
  have hx (x : P.Vert p) : xor (c x) (P.color x) = f u := by
    match x with
    | .inl r => exact const ⟨0,hp⟩ (.inl r)
    | .inr (z,i) => exact const i (.inr z)
  refine ⟨fun b => xor (f u) b, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> cases f u <;> decide
  · intro x
    rw [← hx x]
    cases c x <;> cases P.color x <;> rfl

variable {V : Type}

/-- A copy in a host graph, specified on the labelled edges. -/
def Occurs (p : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ f : P.Vert p → V, Injective f ∧ ∀ e, G.Adj (f (P.src e)) (f (P.dst e))

theorem occurs_iff {G : SimpleGraph V} : P.Occurs p G ↔ P.graph p ⊑ G := by
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨⟨⟨f, ?_⟩,hf⟩⟩
    rintro x y ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact h e
    · exact (h e).symm
  · rintro ⟨f⟩
    exact ⟨f, f.injective, fun e => f.toHom.map_rel' (P.adj e)⟩

theorem hered (p : ℕ) : Hered (fun {_} G => ¬P.Occurs p G) := by
  rintro W W' G H hG ⟨f,hf,h⟩ ⟨g,hg,gadj⟩
  exact hG ⟨f ∘ g, hf.comp hg, fun e => h _ _ (gadj e)⟩

/-- The upper-bound invariant, required for every fixed positive number of copies. -/
def Upper (δ : ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    ¬P.Occurs p G → (ec G : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 + δ)

end Tile
end Erdos571
