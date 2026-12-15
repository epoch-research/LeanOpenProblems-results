import Submission.ConflictTupleCounting

/-!
# Sampling a bipartite pattern inside a complete bipartite host copy

Every coordinate is sampled independently in one side of the biclique;
adjacency holds automatically.  Coordinate injectivity is a stronger but
convenient sufficient condition for injectivity of the resulting copy.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictBiclique

open E571CompleteBipartiteUpper E571EdgeConflict E571VertexEdgeConflict
open E571ConflictTuple

/-- The vertex with index `x` on the side indexed by a two-color value. -/
def side {N : ℕ} (b : Fin 2) (x : Fin N) : Fin N ⊕ Fin N :=
  if b = 0 then Sum.inl x else Sum.inr x

theorem side_injective {N : ℕ} (b : Fin 2) : Function.Injective (side (N := N) b) := by
  intro x y h
  by_cases hb : b = 0 <;> simpa [side, hb] using h

theorem side_eq_index {N : ℕ} (b c : Fin 2) (x y : Fin N)
    (h : side b x = side c y) : x = y := by
  by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp_all [side]

/-- Distinct colors determine adjacent sides of the complete bipartite graph. -/
theorem side_adj {N : ℕ} (b c : Fin 2) (hbc : b ≠ c) (x y : Fin N) :
    (K N N).Adj (side b x) (side c y) := by
  have htwo : ∀ a b : Fin 2, a ≠ b → (a = 0 ↔ b ≠ 0) := by decide
  have hh := htwo b c hbc
  by_cases hb : b = 0
  · have hc : c ≠ 0 := hh.mp hb
    simp [K, side, hb, hc]
  · have hc : c = 0 := by
      by_contra hc
      exact hb (hh.mpr hc)
    simp [K, side, hb, hc]

/-- An arbitrary anchor on the opposite side of a nonempty biclique. -/
def anchor {N : ℕ} (hN : 0 < N) (b : Fin 2) : Fin N ⊕ Fin N :=
  if b = 0 then Sum.inr ⟨0,hN⟩ else Sum.inl ⟨0,hN⟩

theorem anchor_adj {N : ℕ} (hN : 0 < N) (b : Fin 2) (x : Fin N) :
    (K N N).Adj (anchor hN b) (side b x) := by
  by_cases hb : b = 0 <;> simp [K, anchor, side, hb]

section Host

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {m N : ℕ} (F : SimpleGraph (Fin m)) (c : F.Coloring (Fin 2))
variable (i : (K N N).Copy G)

/-- Sample a pattern vertex by a coordinate on its prescribed side. -/
def sample (f : Fin m → Fin N) (a : Fin m) : V := i (side (c a) (f a))

theorem sample_injective (f : Fin m → Fin N) (hf : Function.Injective f) :
    Function.Injective (sample G F c i f) := by
  intro a b hab
  apply hf
  exact side_eq_index (c a) (c b) (f a) (f b) (i.injective hab)

theorem sample_adj (f : Fin m → Fin N) {a b : Fin m} (hab : F.Adj a b) :
    G.Adj (sample G F c i f a) (sample G F c i f b) :=
  i.toHom.map_adj (side_adj (c a) (c b) (c.valid hab) (f a) (f b))

theorem sample_anchor_adj (hN : 0 < N) (b : Fin 2) (x : Fin N) :
    G.Adj (i (anchor hN b)) (i (side b x)) :=
  i.toHom.map_adj (anchor_adj hN b x)

theorem sample_side_injective (b : Fin 2) : Function.Injective (fun x => i (side b x)) :=
  i.injective.comp (side_injective b)

@[simp] theorem sample_update_same (f : Fin m → Fin N) (a : Fin m) (x : Fin N) :
    sample G F c i (Function.update f a x) a = i (side (c a) x) := by
  simp [sample]

@[simp] theorem sample_update_ne (f : Fin m → Fin N) {a b : Fin m} (hab : a ≠ b) (x : Fin N) :
    sample G F c i (Function.update f b x) a = sample G F c i f a := by
  simp [sample, Function.update_of_ne hab]

end Host
end E571ConflictBiclique
