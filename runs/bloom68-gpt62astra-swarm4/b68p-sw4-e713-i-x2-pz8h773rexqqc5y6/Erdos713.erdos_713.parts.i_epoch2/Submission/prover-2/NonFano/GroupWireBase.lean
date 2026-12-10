import Submission.NonFano.Star
import Submission.NonFano.WireMono

/-! # Uniform stars as a thick-codegree wiring

There is one center, one red and `b` blues at each of `r` indices. Only the
leaves have to lie in `X`; adjacency and codegrees are in the whole host.
Unlike `StarTest.Separated`, a wiring does not prescribe any non-incidences.
-/

namespace NonFano
open Finset StarTest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A jointly injective sample of actual stars with a complete rich red–blue rectangle. -/
structure GroupWire (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (L r b : ℕ) where
  sample : Sample r b V
  injective : Function.Injective (slot sample)
  incident : ∀ p : Branch r b, G.Adj (sample p.1).center (branch sample p)
  leaf_mem : ∀ p : Branch r b, branch sample p ∈ X
  rich : Rich G sample L

/-- Forbid the uniform star wiring at cutoff `T₀` on every set of candidate leaves. -/
def NoGroupWire (r b T₀ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ X : Finset V, ¬ Nonempty (GroupWire G X T₀ r b)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {L r b T₀ : ℕ}

namespace GroupWire

/-- The embedding indexes *all* centers and leaves, not just the colored vertices. -/
def vertex (w : GroupWire G X L r b) : Slot r b ↪ V := ⟨_, w.injective⟩

theorem red_mem (w : GroupWire G X L r b) (i : Fin r) : (w.sample i).red ∈ X :=
  w.leaf_mem (i, none)

theorem blue_mem (w : GroupWire G X L r b) (i : Fin r) (u : Fin b) : (w.sample i).blue u ∈ X :=
  w.leaf_mem (i, some u)

theorem red_adj (w : GroupWire G X L r b) (i : Fin r) : G.Adj (w.sample i).center (w.sample i).red :=
  w.incident (i, none)

theorem blue_adj (w : GroupWire G X L r b) (i : Fin r) (u : Fin b) :
    G.Adj (w.sample i).center ((w.sample i).blue u) := w.incident (i, some u)

/-- Forget the non-incidences of a separated, rich sample. -/
def ofSeparated {a : Sample r b V} (hs : Separated G a) (hX : ∀ p, branch a p ∈ X)
    (hr : Rich G a L) : GroupWire G X L r b := ⟨a, hs.injective, hs.incident, hX, hr⟩

/-- Enlarge the leaf set and/or lower the richness threshold, keeping the same sample. -/
def weaken (w : GroupWire G X L r b) {Y : Finset V} {k : ℕ} (hX : X ⊆ Y) (hk : k ≤ L) :
    GroupWire G Y k r b :=
  { w with leaf_mem := fun p => hX (w.leaf_mem p), rich := fun i j u => hk.trans (w.rich i j u) }

/-- Push a wiring through an arbitrary (not necessarily induced) graph copy. -/
def map {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (w : GroupWire G X L r b) (f : G.Copy H) : GroupWire H (X.map f.toEmbedding) L r b := by
  let a : Sample r b W := fun i => ⟨f (w.sample i).center, f (w.sample i).red, fun u => f ((w.sample i).blue u)⟩
  have hs : slot a = f ∘ slot w.sample := by
    funext ⟨i,p⟩; rcases p with _ | (_ | u) <;> rfl
  have hb (p : Branch r b) : branch a p = f (branch w.sample p) := by
    rcases p with ⟨i, _ | u⟩ <;> rfl
  refine { sample := a, injective := ?_, incident := ?_, leaf_mem := ?_, rich := ?_ }
  · rw [hs]; exact f.injective.comp w.injective
  · intro p; rw [hb]; exact f.toHom.map_adj (w.incident p)
  · intro p; rw [hb]; exact mem_map.mpr ⟨_, w.leaf_mem p, rfl⟩
  · intro i j u; exact (w.rich i j u).trans (codeg_le_of_copy f ..)

end GroupWire

theorem NoGroupWire.forbid (h : NoGroupWire r b T₀ G) (hL : T₀ ≤ L) (X : Finset V) :
    ¬ Nonempty (GroupWire G X L r b) := fun ⟨w⟩ => h X ⟨w.weaken Subset.rfl hL⟩

theorem noGroupWire_iff_univ : NoGroupWire r b T₀ G ↔ ¬ Nonempty (GroupWire G univ T₀ r b) :=
  ⟨fun h => h univ, fun h X ⟨w⟩ => h ⟨w.weaken (subset_univ X) le_rfl⟩⟩

theorem NoGroupWire.of_copy {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (h : NoGroupWire r b T₀ H) (f : G.Copy H) : NoGroupWire r b T₀ G :=
  fun X ⟨w⟩ => h (X.map f.toEmbedding) ⟨w.map f⟩

theorem NoGroupWire.of_le {H : SimpleGraph V} [DecidableRel H.Adj] (h : NoGroupWire r b T₀ G)
    (hHG : H ≤ G) : NoGroupWire r b T₀ H := h.of_copy (.ofLE _ _ hHG)

end NonFano
