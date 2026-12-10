import Mathlib

/-! Pure, internally disjoint rooted powers produce a single bipartite forbidden graph. -/
namespace E571Lower
open SimpleGraph
variable {R U W : Type*} {p : ℕ}

private def forgetIndex : R ⊕ (Fin p × U) → R ⊕ U := Sum.map id Prod.snd

private def compatible : R ⊕ (Fin p × U) → R ⊕ (Fin p × U) → Prop
  | .inr a, .inr b => a.1 = b.1
  | _, _ => True

/-- Vertex set of the rooted power: one common copy of `R`, `p` disjoint copies of `U`.
For `p>0` this is the union of `p` copies as a graph. -/
def purePower (T : SimpleGraph (R ⊕ U)) (p : ℕ) : SimpleGraph (R ⊕ (Fin p × U)) where
  Adj x y := T.Adj (forgetIndex x) (forgetIndex y) ∧ compatible x y
  symm := ⟨by rintro (r|u) (r'|u') ⟨h,h'⟩ <;>
    exact ⟨h.symm, by first | trivial | exact Eq.symm h'⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem purePower_isBipartite {T : SimpleGraph (R ⊕ U)} (hp : T.IsBipartite) (p : ℕ) :
    (purePower T p).IsBipartite :=
  Colorable.of_hom (show purePower T p →g T from ⟨forgetIndex, fun h => h.1⟩) hp

private def ith (T : SimpleGraph (R ⊕ U)) (i : Fin p) : T.Copy (purePower T p) where
  toHom := ⟨Sum.map id (Prod.mk i), by
    rintro (r|u) (r'|u') h <;> exact ⟨h, by trivial⟩⟩
  injective' := by
    rintro (r|u) (r'|u') h <;> simp_all

/-- A bounded number of labelled embeddings over each root map rules out the
single disjoint power, not just an unspecified forbidden family. -/
theorem purePower_free_of_fibres {T : SimpleGraph (R ⊕ U)} {G : SimpleGraph W}
    (u₀ : U) [Fintype R] [Fintype U] [Fintype W]
    (h : ∀ ρ : R → W, Nat.card {f : T.Copy G // ∀ r, f (.inl r) = ρ r} < p) :
    (purePower T p).Free G := by
  classical
  rintro ⟨f⟩
  let ρ (r : R) := f (.inl r)
  let e (i : Fin p) : {g : T.Copy G // ∀ r, g (.inl r) = ρ r} := ⟨f.comp (ith T i), fun _ => rfl⟩
  have hi : Function.Injective e := by
    intro i j hij
    have hh := congrArg (fun z : {g : T.Copy G // ∀ r, g (.inl r) = ρ r} => z.val (.inr u₀)) hij
    change f (.inr (i,u₀)) = f (.inr (j,u₀)) at hh
    exact congrArg Prod.fst (Sum.inr.inj <| f.injective hh)
  have hh := Nat.card_le_card_of_injective e hi
  rw [Nat.card_fin] at hh
  exact (h ρ).not_ge hh

end E571Lower
