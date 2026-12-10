import Submission.Lower.Power

/-!
# The trimmed two-sided apex construction

Each private vertex acquires one edge, to the new root for its side. For a
disconnected template we do this separately in each connected component. We
use only the nonempty private sides, so the operation creates no isolates.
-/

namespace Erdos571.Densify

open SimpleGraph Erdos571.Alg

variable {R U L : Type} (T : SimpleGraph (R ⊕ U))

/-- Add a set `L` of roots and give each private vertex exactly one new root neighbour. -/
def attach (l : U → L) : SimpleGraph ((R ⊕ L) ⊕ U) where
  Adj
    | .inl (.inl r), .inl (.inl s) => T.Adj (.inl r) (.inl s)
    | .inl (.inl r), .inr v => T.Adj (.inl r) (.inr v)
    | .inr u, .inl (.inl s) => T.Adj (.inr u) (.inl s)
    | .inr u, .inr v => T.Adj (.inr u) (.inr v)
    | .inl (.inr a), .inr v => a = l v
    | .inr u, .inl (.inr a) => a = l u
    | _, _ => False
  symm.symm := by
    rintro ((r | a) | u) ((s | b) | v) h <;> first | exact h | exact h.symm
  loopless.irrefl := by rintro ((r | a) | u) <;> first | exact T.irrefl | exact id

instance (l : U → L) [DecidableRel T.Adj] [DecidableEq L] : DecidableRel (attach T l).Adj := by
  rintro ((r | a) | u) ((s | b) | v) <;> dsimp [attach] <;> infer_instance

/-- The old vertices in the augmented template. -/
def oldCopy (l : U → L) : Copy T (attach T l) := by
  let f := (Function.Embedding.inl : R ↪ R ⊕ L).sumMap (Function.Embedding.refl U)
  exact ⟨⟨f, by rintro (r | u) (s | v) h <;> exact h⟩, f.injective⟩

@[simp] theorem oldCopy_inl (l : U → L) (r : R) : oldCopy T l (.inl r) = .inl (.inl r) := rfl
@[simp] theorem oldCopy_inr (l : U → L) (u : U) : oldCopy T l (.inr u) = .inr u := rfl

private def dartEquiv (l : U → L) : T.Dart ⊕ (U ⊕ U) ≃ (attach T l).Dart where
  toFun
    | .inl d => (oldCopy T l).toHom.mapDart d
    | .inr (.inl u) => ⟨(.inl (.inr (l u)), .inr u), rfl⟩
    | .inr (.inr u) => ⟨(.inr u, .inl (.inr (l u))), rfl⟩
  invFun
    | ⟨(.inl (.inl r), .inl (.inl s)), h⟩ => .inl ⟨(.inl r, .inl s), h⟩
    | ⟨(.inl (.inl r), .inr v), h⟩ => .inl ⟨(.inl r, .inr v), h⟩
    | ⟨(.inr u, .inl (.inl s)), h⟩ => .inl ⟨(.inr u, .inl s), h⟩
    | ⟨(.inr u, .inr v), h⟩ => .inl ⟨(.inr u, .inr v), h⟩
    | ⟨(.inl (.inr _), .inr v), _⟩ => .inr (.inl v)
    | ⟨(.inr u, .inl (.inr _)), _⟩ => .inr (.inr u)
    | ⟨(.inl (.inl _), .inl (.inr _)), h⟩
    | ⟨(.inl (.inr _), .inl _), h⟩ => False.elim h
  left_inv := by
    rintro (⟨⟨r | u, s | v⟩, _⟩ | u | u) <;> rfl
  right_inv := by
    rintro ⟨⟨(r | a) | u, (s | b) | v⟩, h⟩ <;> first | rfl | exact False.elim h | skip
    · obtain rfl : a = l v := h
      rfl
    · obtain rfl : b = l u := h
      rfl

open Classical in
theorem attach_edges [Fintype R] [Fintype U] [Fintype L] (l : U → L) :
    (attach T l).edgeFinset.card = T.edgeFinset.card + Fintype.card U := by
  have h := Fintype.card_congr (dartEquiv T l)
  simp only [Fintype.card_sum, dart_card_eq_twice_card_edges] at h
  omega

theorem attach_independent (l : U → L) (h : ∀ r s : R, ¬ T.Adj (.inl r) (.inl s)) :
    ∀ a b : R ⊕ L, ¬ (attach T l).Adj (.inl a) (.inl b) := by
  rintro (r | a) (s | b) <;> first | exact h _ _ | exact id

theorem attach_no_isolates {l : U → L} (hl : Function.Surjective l)
    (h : ∀ x, ∃ y, T.Adj x y) : ∀ x, ∃ y, (attach T l).Adj x y := by
  rintro ((r | a) | u)
  · obtain ⟨y, hy⟩ := h (.inl r)
    exact ⟨_, (oldCopy T l).toHom.map_adj hy⟩
  · obtain ⟨v, rfl⟩ := hl a
    exact ⟨.inr v, rfl⟩
  · exact ⟨.inl (.inr (l u)), rfl⟩

/-- With no unused labels, every new root is joined to an old vertex. -/
theorem attach_preconnected {l : U → L} (hl : Function.Surjective l) (hc : T.Preconnected) :
    (attach T l).Preconnected := by
  have reach (x) : ∃ y, (attach T l).Reachable x (oldCopy T l y) := by
    rcases x with (r | a) | u
    · exact ⟨.inl r, .rfl⟩
    · obtain ⟨u,rfl⟩ := hl a
      exact ⟨.inr u, (show (attach T l).Adj (.inl (.inr (l u))) (.inr u) from rfl).reachable⟩
    · exact ⟨.inr u, .rfl⟩
  intro x y
  obtain ⟨a,ha⟩ := reach x
  obtain ⟨b,hb⟩ := reach y
  exact ha.trans (((hc a b).map (oldCopy T l).toHom).trans hb.symm)

variable (c : T.Coloring Bool)

/-- Only the private sides which occur in the template index new roots. -/
def Side := Set.range fun u : U ↦ (T.connectedComponentMk (.inr u), c (.inr u))

instance [Finite R] [Finite U] : Finite (Side T c) := inferInstanceAs (Finite (Set.range _))

/-- The new neighbour of a private vertex. -/
def sideOf (u : U) : Side T c := ⟨_, u, rfl⟩

theorem sideOf_surjective : Function.Surjective (sideOf T c) := by
  rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩

/-- The componentwise `F_*(1)` of Kang–Kim–Liu. -/
abbrev apex := attach T (sideOf T c)

/-- A connected template acquires at most two new roots (one per occupied private side). -/
theorem card_side_le_two [Fintype (Side T c)] (hc : T.Preconnected) : Fintype.card (Side T c) ≤ 2 := by
  have := hc.subsingleton_connectedComponent
  simpa using Fintype.card_le_of_injective (fun a : Side T c ↦ a.val.2)
    (fun a b hab ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _) hab))

def apexColor : (apex T c).Coloring Bool := Coloring.mk (fun x ↦ match x with
    | .inl (.inl r) => c (.inl r)
    | .inl (.inr a) => !a.val.2
    | .inr u => c (.inr u)) (by
  rintro ((r | a) | u) ((s | b) | v) h <;> first | exact c.valid h | exact False.elim h | skip
  · obtain rfl : a = sideOf T c v := h
    simp [sideOf]
  · obtain rfl : b = sideOf T c u := h
    simp [sideOf])

theorem apex_bipartite : (apex T c).IsBipartite := by simpa using (apexColor T c).colorable

/-- The component of the old template in which a powered vertex is built. -/
def piece {t : ℕ} : (R ⊕ Side T c) ⊕ (Fin t × U) → T.ConnectedComponent
  | .inl (.inl r) => T.connectedComponentMk (.inl r)
  | .inl (.inr a) => a.val.1
  | .inr (_, u) => T.connectedComponentMk (.inr u)

theorem piece_eq_of_adj {t : ℕ} {x y} (h : (cleanPower (apex T c) t).Adj x y) :
    piece T c x = piece T c y := by
  rcases x with (r | a) | ⟨i,u⟩ <;> rcases y with (s | b) | ⟨j,v⟩
  all_goals first | exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := T) h.2
                  | exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := T) h
                  | exact False.elim h.2 | skip
  · obtain rfl : a = sideOf T c v := h; rfl
  · obtain rfl : b = sideOf T c u := h; rfl

end Erdos571.Densify
