import FormalConjecturesUtil

/-! # Gluing exact odd-walk-length layers by their residue classes -/

namespace Erdos74
open SimpleGraph

theorem colorable_of_layer_mod_three {V : Type*} (G : SimpleGraph V)
    (lvl : V → ℕ) (k : ℕ)
    (hadj : ∀ {v w : V}, G.Adj v w → lvl v ≤ lvl w + 2)
    (hcol : ∀ r : ℕ, (G.induce {v | lvl v = r}).Colorable k) : G.Colorable (3*k) := by
  classical
  let inner (r : ℕ) (v : V) (h : lvl v = r) : Fin k :=
    (hcol r).some ⟨v,h⟩
  have inner_lift (r : ℕ) (v : V) (h : lvl v = r) : inner r v h = inner (lvl v) v rfl := by
    subst r
    rfl
  let outer (v : V) : Fin 3 := ⟨lvl v % 3, Nat.mod_lt _ (by decide)⟩
  let c : V → Fin 3 × Fin k := fun v => (outer v, inner (lvl v) v rfl)
  let C : G.Coloring (Fin 3 × Fin k) := .mk c (by
    intro v w h e
    have e₁ : lvl v % 3 = lvl w % 3 := congrArg (fun p => (p.1 : Fin 3).val) e
    have h₁ := hadj h
    have h₂ := hadj h.symm
    have eqv : lvl v = lvl w := by omega
    have e₂ : inner (lvl v) v rfl = inner (lvl w) w rfl := congrArg Prod.snd e
    have ei : inner (lvl w) v eqv = inner (lvl v) v rfl := inner_lift _ _ eqv
    exact ((hcol (lvl w)).some.valid (v := ⟨v,eqv⟩) (w := ⟨w,rfl⟩) h) (ei.trans e₂))
  simpa using C.colorable

theorem bipartite_induce_of_no_odd_root {V : Type*} (G : SimpleGraph V) (S : Set V)
    (h : ∀ v ∈ S, ∀ p : G.Walk v v, ¬Odd p.length) : (G.induce S).IsBipartite := by
  apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
  intro v p
  let φ : G.induce S →g G := ⟨Subtype.val, fun hadj => hadj⟩
  exact Nat.not_odd_iff_even.mp (by simpa using h v.val v.property (p.map φ))
end Erdos74
