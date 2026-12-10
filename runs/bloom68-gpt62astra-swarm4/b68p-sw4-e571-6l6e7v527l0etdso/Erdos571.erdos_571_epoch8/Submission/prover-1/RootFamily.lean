import Submission.ApexGraph
import Submission.RootedLower

/-! Density data and uniform upper estimates on the finite rooted powers of a template. -/

open Asymptotics Filter SimpleGraph Erdos571.Lower

namespace Erdos571.Apex

abbrev Upper {V : Type} (H : SimpleGraph V) (α : ℝ) :=
  (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α)

structure RootFamily (u e : ℕ) where
  R : Type
  U : Type
  [finR : Fintype R]
  [finU : Fintype U]
  [hasRoot : Nonempty R]
  S : Skel (R ⊕ U)
  rootIndep : ∀ r s : R, ¬ S.G.Adj (.inl r) (.inl s)
  conn : S.G.Connected
  both : ∀ b : Bool, ∃ x : U, S.side (.inr x) = b
  cardU : Nat.card U = u
  cardE : Nat.card S.G.edgeSet = e
  pos : 0 < u
  le : u ≤ e
  upper : ∀ p : ℕ, Upper (power S.G (Prefix p)) (2 - (u:ℝ)/e)

attribute [instance] RootFamily.finR RootFamily.finU RootFamily.hasRoot

lemma Skel.bipartite {V : Type} (S : Skel V) : S.G.IsBipartite := by
  let f : Bool ↪ Fin 2 := (Fintype.equivFin Bool).toEmbedding
  exact ⟨⟨f ∘ S.side, fun ha => f.injective.ne (S.proper ha)⟩⟩

end Erdos571.Apex
