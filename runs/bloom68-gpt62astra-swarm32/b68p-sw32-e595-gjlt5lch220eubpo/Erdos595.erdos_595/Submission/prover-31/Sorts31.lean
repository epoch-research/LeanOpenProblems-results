import FormalConjecturesUtil
/-! # Base arcs and clone blocks for countable palettes -/
namespace Erdos595.Sorts31
open Function Set

structure Base where
  val : Set (Set (Set ℕ))

/-- An arbitrarily colored increasing arc has a consecutive arc of the same color somewhere,
using a base wellorder too large to assign distinct incoming palettes at every point. -/
theorem indices : ∃ (I A : Type) (_ : LinearOrder A) (_ : WellFoundedLT A)
    (s t : A → I), (∀ a, s a ≠ t a) ∧
    ∀ lab : A → Set ℕ, ∃ a b, a < b ∧ t a = s b ∧ lab a = lab b := by
  classical
  let I := Base
  obtain ⟨oi, wi⟩ := exists_wellFoundedLT I
  letI := oi
  letI := wi
  let A := {z : I ×ₗ I // (ofLex z).1 < (ofLex z).2}
  let arc (i j : I) (h : i < j) : A := ⟨toLex (i,j), h⟩
  refine ⟨I, A, inferInstance, inferInstance, fun z ↦ (ofLex z.val).1,
    fun z ↦ (ofLex z.val).2, fun a ↦ a.property.ne, ?_⟩
  intro lab
  let g (j : I) : Set (Set ℕ) := {u | ∃ (i : I) (h : i < j), lab (arc i j h) = u}
  have hb : ¬Injective g := fun hg ↦ cantor_injective (fun z ↦ g (⟨z⟩ : I)) (fun _ _ h ↦ congrArg Base.val (hg h))
  obtain ⟨x,y,e,hne⟩ := not_injective_iff.mp hb
  wlog hxy : x < y generalizing x y
  · exact this y x e.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hxy) hne.symm)
  have hy : lab (arc x y hxy) ∈ g y := ⟨_,hxy,rfl⟩
  obtain ⟨z,hzx,he⟩ := (show lab (arc x y hxy) ∈ g x by rwa [e])
  refine ⟨arc z x hzx, arc x y hxy, ?_, rfl, he⟩
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hzx)

structure Clone where
  val : Set (Set ℕ × ℕ)

/-- In one fiber allowing a collision for every natural-valued coloring. -/
theorem manyClones [LinearOrder Clone] (lab : Clone → Set ℕ) :
    ∃ S, ∀ c : Clone → ℕ, ∃ x y, x < y ∧ lab x = S ∧ lab y = S ∧ c x = c y := by
  classical
  by_contra! h
  choose f hf using h
  let enc (a : Clone) : Set ℕ × ℕ := (lab a, f (lab a) a)
  have hinj : Injective enc := by
    intro x y he
    have he1 : lab x = lab y := congrArg Prod.fst he
    have he2 : f (lab x) x = f (lab x) y := (congrArg Prod.snd he : f (lab x) x = f (lab y) y).trans (by rw [he1])
    rcases lt_trichotomy x y with hlt|rfl|hgt
    · exact False.elim (hf (lab x) x y hlt rfl he1.symm he2)
    · rfl
    · exact False.elim (hf (lab x) y x hgt he1.symm rfl he2.symm)
  apply cantor_injective (fun t : Set (Set ℕ × ℕ) ↦ enc ⟨t⟩)
  exact fun a b e ↦ congrArg Clone.val (hinj e)
end Erdos595.Sorts31
