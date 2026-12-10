import Submission.RGCut

/-! Realizing a disjoint rectangle as a two-colored subgraph, without identifying
any vertices of a route. -/
namespace E571.RG
open Finset SimpleGraph Function

variable {V : Type} (G : SimpleGraph V) (X Y : Finset V)

def cross : SimpleGraph (X ⊕ Y) where
  Adj a b := match a, b with
    | .inl x, .inr y => G.Adj x.val y.val
    | .inr y, .inl x => G.Adj y.val x.val
    | _, _ => False
  symm := ⟨by rintro (x|y) (x'|y') h <;> first | exact G.adj_symm h | exact h⟩
  loopless := ⟨by rintro (x|y) <;> exact id⟩

def side : X ⊕ Y → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

theorem cross_proper : Proper (cross G X Y) (side X Y) := by
  rintro (x|y) (x'|y') h <;> first | exact False.elim h | simp [side]

theorem cross_degree_left [DecidableRel (cross G X Y).Adj] (x : X) :
    (cross G X Y).degree (.inl x) = degTo G Y x := by
  classical
  symm
  unfold degTo SimpleGraph.degree
  apply card_bij (fun y hy ↦ Sum.inr (⟨y, (mem_filter.mp hy).1⟩ : Y))
  · intro y hy
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hy).2
  · intro a ha b hb eq
    exact congrArg Subtype.val (Sum.inr.inj eq)
  · rintro (a|b) h
    · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
    · exact ⟨b, mem_filter.mpr ⟨b.property, ((cross G X Y).mem_neighborFinset (.inl x) (.inr b)).mp h⟩, rfl⟩

theorem cross_degree_right [DecidableRel (cross G X Y).Adj] (y : Y) :
    (cross G X Y).degree (.inr y) = degTo G X y := by
  classical
  symm
  unfold degTo SimpleGraph.degree
  apply card_bij (fun x hx ↦ Sum.inl (⟨x, (mem_filter.mp hx).1⟩ : X))
  · intro x hx
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hx).2
  · intro a ha b hb eq
    exact congrArg Subtype.val (Sum.inl.inj eq)
  · rintro (a|b) h
    · exact ⟨a, mem_filter.mpr ⟨a.property, ((cross G X Y).mem_neighborFinset (.inr y) (.inl a)).mp h⟩, rfl⟩
    · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp h)

/-- Compose the entire vertex map, keeping caps, ports and all private track vertices. -/
theorem map_route {W : Type} {H : SimpleGraph W} (f : W ↪ V)
    (hf : ∀ ⦃a b⦄, H.Adj a b → G.Adj (f a) (f b)) {P : Pat} {m : ℕ} :
    Route P m H → Route P m G := by
  rintro ⟨z,h₁,h₂,ht⟩
  exact ⟨z.trans f, fun i ↦ hf (h₁ i), fun i ↦ hf (h₂ i), fun e i ↦ hf (ht e i)⟩

theorem route_of_cross (hd : Disjoint X Y) {P : Pat} {m : ℕ} :
    Route P m (cross G X Y) → Route P m G := by
  let f : X ⊕ Y ↪ V := ⟨Sum.elim Subtype.val Subtype.val,
    Subtype.val_injective.sumElim Subtype.val_injective (by
      intro x y eq
      exact disjoint_left.mp hd x.property (eq ▸ y.property))⟩
  apply map_route G f
  rintro (a|b) (a'|b') h <;> first | exact h | exact False.elim h

end E571.RG
