import Submission.BlockEntropySourceFactor

/-!
# Full even paths, with all internal vertices retained

The two half paths are ordinary `pathGraph (s+1)` trees and meet only at their
last vertex.  The resulting graph is isomorphic to `pathGraph (2*s+1)`.
Both ordinary and oriented laws retain every half-path coordinate.
-/

noncomputable section
open scoped Classical
attribute [local instance 2000] Erdos571.BlockEntropy.Source.assignmentFintype
attribute [local instance 2000] Erdos571.BlockEntropy.Source.withoutFintype
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Erdos571.BlockEntropy.Source
open Finset SimpleGraph StationaryTree TreeCut

/-- The converse of leaf pruning, proved by connectivity and the degree sum. -/
theorem isTree_of_leaf {W : Type*} [Fintype W] {T : SimpleGraph W} {v p : W}
    (h : Leaf T v p) (ht : (prune T v).IsTree) : T.IsTree := by
  let p' : Without v := ⟨p, h.ne.symm⟩
  have hc : T.Connected := by
    apply (connected_iff_exists_forall_reachable T).mpr
    refine ⟨p, ?_⟩
    intro x
    by_cases hx : x = v
    · subst x
      exact h.adj.symm.reachable
    · let e : prune T v →g T := ⟨Subtype.val, fun {_ _} he => he⟩
      exact (ht.connected p' ⟨x,hx⟩).map e
  have hd : (∑ x : W, T.degree x) = 2 + ∑ x : Without v, (prune T v).degree x := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ v, h.degree]
    simp_rw [h.degree_prune]
    rw [Finset.sum_add_distrib]
    have he (x : Without v) : x.val = p ↔ x = p' := by simp [p', Subtype.ext_iff]
    simp_rw [he]
    simp only [Finset.sum_ite_eq', mem_univ, if_true]
    rw [add_comm (∑ x : Without v, (prune T v).degree x), ← add_assoc]
  rw [T.sum_degrees_eq_twice_card_edges, (prune T v).sum_degrees_eq_twice_card_edges] at hd
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, ?_⟩
  have hp := ht.card_edgeFinset
  have hv := card_without_add_one v
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

/-- Deleting the last vertex from a path deletes exactly its last edge. -/
def pathPruneIso (s : ℕ) : pathGraph (s+1) ≃g prune (pathGraph (s+2)) (Fin.last (s+1)) where
  toEquiv := finSuccAboveEquiv (Fin.last (s+1))
  map_rel_iff' := by
    intro x y
    simp [prune_adj, pathGraph_adj, finSuccAboveEquiv, Fin.succAbove_last]

theorem path_isTree (s : ℕ) : (pathGraph (s+1)).IsTree := by
  induction s with
  | zero =>
    change (pathGraph 1).IsTree
    exact IsTree.of_subsingleton
  | succ s ih =>
    apply isTree_of_leaf (v := Fin.last (s+1)) (p := (Fin.last s).castSucc)
    · intro w
      rw [pathGraph_adj]
      simp only [Fin.val_last, Fin.val_castSucc]
      constructor
      · intro hw
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_last]
        have := w.isLt
        omega
      · intro hw
        subst w
        simp
    · exact (pathPruneIso s).isTree_iff.mp ih

abbrev HalfVertex (s : ℕ) := Fin (s+1)
abbrev EvenVertex (s : ℕ) := JoinVertex (HalfVertex s) (Fin.last s)

def evenGraph (s : ℕ) : SimpleGraph (EvenVertex s) :=
  joinGraph (pathGraph (s+1)) (pathGraph (s+1)) (Fin.last s) (Fin.last s)

theorem even_isTree (s : ℕ) : (evenGraph s).IsTree :=
  join_isTree (path_isTree s) (path_isTree s) _ _

def evenLeft (s : ℕ) : EvenVertex s := Sum.inl 0
def evenRight (s : ℕ) : EvenVertex s := inRight (Fin.last s) (Fin.last s) 0

/-- Read the second half in reverse order in the full even path. -/
def evenIndex (s : ℕ) : EvenVertex s → Fin (2*s+1)
  | .inl x => ⟨x.val, by have := x.isLt; omega⟩
  | .inr y => ⟨2*s-y.val.val, by omega⟩

theorem evenIndex_bijective (s : ℕ) : Function.Bijective (evenIndex s) := by
  constructor
  · intro x y he
    have hh := congrArg Fin.val he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Fin.ext hh)
      | inr y =>
        have hy : y.val.val < s := Fin.val_lt_last y.property
        have hx := x.isLt
        simp only [evenIndex] at hh
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hx : x.val.val < s := Fin.val_lt_last x.property
        have hy := y.isLt
        simp only [evenIndex] at hh
        omega
      | inr y =>
        have hx := x.val.isLt
        have hy := y.val.isLt
        apply congrArg Sum.inr
        apply Subtype.ext
        apply Fin.ext
        simp only [evenIndex] at hh
        omega
  · intro z
    by_cases hz : z.val ≤ s
    · exact ⟨Sum.inl ⟨z.val, by omega⟩, Fin.ext rfl⟩
    · let y : Fin (s+1) := ⟨2*s-z.val, by have := z.isLt; omega⟩
      have hy : y ≠ Fin.last s := by
        intro he
        have hh := congrArg Fin.val he
        have := z.isLt
        dsimp [y] at hh
        omega
      refine ⟨Sum.inr ⟨y,hy⟩, ?_⟩
      apply Fin.ext
      change 2*s-(2*s-z.val) = z.val
      have := z.isLt
      omega

/-- A literal full path of `2*s` edges, not an endpoint-kernel replacement. -/
def evenPathIso (s : ℕ) : evenGraph s ≃g pathGraph (2*s+1) where
  toEquiv := Equiv.ofBijective (evenIndex s) (evenIndex_bijective s)
  map_rel_iff' := by
    intro x y
    change (pathGraph (2*s+1)).Adj (evenIndex s x) (evenIndex s y) ↔ (evenGraph s).Adj x y
    cases x with
    | inl x =>
      cases y with
      | inl y => simp [evenIndex, evenGraph, joinGraph, pathGraph_adj]
      | inr y =>
        have hx := x.isLt
        have hy : y.val.val < s := Fin.val_lt_last y.property
        simp only [pathGraph_adj, evenIndex, evenGraph, joinGraph, Fin.ext_iff, Fin.val_last]
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hy := y.isLt
        have hx : x.val.val < s := Fin.val_lt_last x.property
        simp only [pathGraph_adj, evenIndex, evenGraph, joinGraph, Fin.ext_iff, Fin.val_last]
        omega
      | inr y =>
        have hx := x.val.isLt
        have hy := y.val.isLt
        simp only [pathGraph_adj, evenIndex, evenGraph, joinGraph]
        omega

theorem even_endpoints_ne {s : ℕ} (hs : 0 < s) : evenLeft s ≠ evenRight s := by
  intro he
  have hh := (overlap_iff (Fin.last s) (Fin.last s) 0 0).mp he
  have hz := congrArg Fin.val hh.2
  simp at hz
  omega

@[simp] theorem even_card (s : ℕ) : Fintype.card (EvenVertex s) = 2*s+1 := by
  rw [Fintype.card_congr (evenPathIso s).toEquiv, Fintype.card_fin]

/-- Alternating proper colors, starting at the prescribed endpoint part. -/
def pathColor (c : Bool) (s : ℕ) (i : HalfVertex s) : Bool :=
  if i.val % 2 = 0 then c else !c

@[simp] theorem pathColor_zero (c : Bool) (s : ℕ) : pathColor c s 0 = c := by simp [pathColor]

theorem pathColor_proper (c : Bool) (s : ℕ) : ProperColor (pathGraph (s+1)) (pathColor c s) := by
  intro i j he
  rw [pathGraph_adj] at he
  have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · omega
  · cases c <;> simp [pathColor, hi, hj]
  · cases c <;> simp [pathColor, hi, hj]
  · omega

def evenColor (c : Bool) (s : ℕ) : EvenVertex s → Bool :=
  joinColor (Fin.last s) (pathColor c s) (pathColor c s)

theorem evenColor_proper (c : Bool) (s : ℕ) : ProperColor (evenGraph s) (evenColor c s) :=
  properColor_join _ _ _ _ (pathColor_proper c s) (pathColor_proper c s) rfl

@[simp] theorem evenColor_left (c : Bool) (s : ℕ) : evenColor c s (evenLeft s) = c := by
  exact pathColor_zero c s

@[simp] theorem evenColor_right (c : Bool) (s : ℕ) : evenColor c s (evenRight s) = c := by
  have h := congrFun (joinColor_right (Fin.last s) (Fin.last s)
    (pathColor c s) (pathColor c s) rfl) 0
  exact h.trans (pathColor_zero c s)

section Laws
variable {V : Type*} [Fintype V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def halfPathLaw (hG : ∀ v, 0 < G.degree v) (s : ℕ) : Law (HalfVertex s → V) :=
  treeLaw G hG (path_isTree s)

def orientedHalfPathLaw (hG : ∀ v, 0 < G.degree v) (side : V → Bool)
    (hside : ProperColor G side) (c : Bool) (s : ℕ) : Law (HalfVertex s → V) :=
  orientedLaw G hG (path_isTree s) side (pathColor c s) hside (pathColor_proper c s)

/-- Exact reflected law of all the vertices of the full even path. -/
theorem even_joint (hG : ∀ v, 0 < G.degree v) (s : ℕ) :
    (treeLaw G hG (even_isTree s)).map (restrictJoin (Fin.last s) (Fin.last s)) =
      (halfPathLaw G hG s).reflection (fun φ => φ (Fin.last s)) := by
  unfold halfPathLaw Law.reflection
  exact treeLaw_join G hG (path_isTree s) (path_isTree s) (Fin.last s) (Fin.last s)

/-- The two full halves carry the same inherited orientation, even when their
midpoint color differs from the endpoint color. -/
theorem oriented_even_joint (hG : ∀ v, 0 < G.degree v) (side : V → Bool)
    (hside : ProperColor G side) (c : Bool) (s : ℕ) :
    (orientedLaw G hG (even_isTree s) side (evenColor c s) hside
      (evenColor_proper c s)).map (restrictJoin (Fin.last s) (Fin.last s)) =
      (orientedHalfPathLaw G hG side hside c s).reflection (fun φ => φ (Fin.last s)) := by
  unfold orientedHalfPathLaw Law.reflection
  exact orientedLaw_join G hG (path_isTree s) (path_isTree s) (Fin.last s) (Fin.last s)
    side (pathColor c s) (pathColor c s) hside (pathColor_proper c s) (pathColor_proper c s) rfl

end Laws
end Erdos571.BlockEntropy.Source
