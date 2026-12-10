import FormalConjecturesUtil

/-! # Bounded routing outside a set of target vertices -/

namespace Erdos184
open SimpleGraph
open scoped Classical
variable {V : Type*}

/-- Finite-length reachability; no connectedness assumption outside this pair. -/
def ReachIn (H : SimpleGraph V) (l : ℕ) (u v : V) : Prop := ∃ p : H.Walk u v, p.length ≤ l

namespace ReachIn
lemma refl {H : SimpleGraph V} (x : V) (l : ℕ) : ReachIn H l x x := ⟨.nil, Nat.zero_le _⟩
lemma of_adj {H : SimpleGraph V} {x y : V} (h : H.Adj x y) : ReachIn H 1 x y :=
  ⟨h.toWalk, by simp⟩
lemma add {H : SimpleGraph V} {a b : ℕ} {u v w : V} (p : ReachIn H a u v) (q : ReachIn H b v w) :
    ReachIn H (a+b) u w := by
  obtain ⟨p,hp⟩ := p; obtain ⟨q,hq⟩ := q
  exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩
lemma mono {H : SimpleGraph V} {a b : ℕ} {u v : V} (p : ReachIn H a u v) (h : a ≤ b) :
    ReachIn H b u v := by obtain ⟨p,hp⟩ := p; exact ⟨p, hp.trans h⟩
end ReachIn

/-- The graph allowed for connecting two vertices `u,v` of `A`: avoid forbidden vertices
`B` and forbidden edges `F`, use no edge internal to `A`, and no other vertices in `A`. -/
def routeGraph (G : SimpleGraph V) (A : Finset V) (F : SimpleGraph V) (B : Finset V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ F.Adj x y ∧ (x ∉ A ∨ y ∉ A) ∧
    x ∉ B ∧ y ∉ B ∧ (x ∉ A ∨ x = u ∨ x = v) ∧ (y ∉ A ∨ y = u ∨ y = v)
  symm := ⟨by intro x y ⟨h,hn,ha,hx,hy,hx',hy'⟩; exact ⟨h.symm, fun h' => hn h'.symm, ha.symm, hy,hx,hy',hx'⟩⟩
  loopless := ⟨by intro x h; exact G.loopless.irrefl _ h.1⟩

lemma routeGraph_le {G F : SimpleGraph V} {A B : Finset V} {u v : V} : routeGraph G A F B u v ≤ G := fun _ _ h => h.1

/-- Inputs for a uniform single-demand routing lemma. `M` is the used-edge budget,
`b` a forbidden-vertex budget, `d` a used-degree budget outside the forbidden set. -/
def RouteOracle [Fintype V] (G : SimpleGraph V) (A : Finset V) (rel : V → V → Prop)
    (len M b d : ℕ) : Prop :=
  ∀ (F : SimpleGraph V) (B : Finset V) (u v : V), u ∈ A → v ∈ A → u ∉ B → v ∉ B →
    rel u v → F.edgeFinset.card ≤ M → B.card ≤ b → (∀ x ∉ B, F.degree x ≤ d) →
    ReachIn (routeGraph G A F B u v) len u v
end Erdos184
