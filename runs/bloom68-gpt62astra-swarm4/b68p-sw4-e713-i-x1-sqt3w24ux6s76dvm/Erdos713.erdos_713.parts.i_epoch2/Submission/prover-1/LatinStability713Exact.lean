import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Perm.Basic

/-! # Latin squares with involutive relative rows

Normalize the rows by one row. Their range is precisely their centralizer in the
permutation group. Evaluation at *any* column is a bijection from this group
onto the column set; in particular this is a regular elementary abelian action.
The positive-order assumption matters (there is also an empty Latin square).
-/

namespace LatinStability713

open Function Equiv

/-- The cardinality consequence of exponent dividing two, including the trivial group. -/
theorem card_pow_two_of_square_one {G : Type*} [Group G] [Finite G]
    (h : ∀ x : G, x * x = 1) : ∃ k : ℕ, Nat.card G = 2 ^ k :=
  IsPGroup.exists_card_eq (p := 2) (G := G) (fun x ↦ ⟨1, by simpa [pow_two] using h x⟩)

/-- A stronger structural version of the exact order lemma. The subgroup is the
set of normalized rows, not just some abstract group of the right order. -/
theorem exact_regular_group {R U : Type*} (f : R → Perm U) (base : R)
    (latin : ∀ x, Bijective (fun i ↦ f i x))
    (rel : ∀ i j, Involutive (⇑((f j)⁻¹ * f i))) :
    ∃ H : Subgroup (Perm U),
      (H : Set (Perm U)) = Set.range (fun i ↦ (f base)⁻¹ * f i) ∧
      (∀ h : H, h * h = 1) ∧ (∀ g h : H, g * h = h * g) ∧
      (∀ e : U, Bijective (fun h : H ↦ (h : Perm U) e)) := by
  let L := fun i ↦ (f base)⁻¹ * f i
  have invrel (i j) : ((f j)⁻¹ * f i)⁻¹ = (f j)⁻¹ * f i :=
    inv_eq_of_mul_eq_one_right (Equiv.ext (rel i j))
  have invL (i) : (L i)⁻¹ = L i := invrel i base
  have commute (i j) : L i * L j = L j * L i := by
    have step : (L j)⁻¹ * L i = (f j)⁻¹ * f i := by simp [L, mul_assoc]
    have he : ((L j)⁻¹ * L i)⁻¹ = (L j)⁻¹ * L i := by rw [step, invrel]
    simpa only [mul_inv_rev, inv_inv, invL] using he
  let H := Subgroup.centralizer (Set.range L)
  have memL (i) : L i ∈ H := Subgroup.mem_centralizer_iff.mpr (by
    rintro _ ⟨j, rfl⟩; exact commute j i)
  have col (e : U) : Bijective (fun i ↦ L i e) :=
    (f base).symm.bijective.comp (latin e)
  have ev (e : U) : Bijective (fun h : H ↦ (h : Perm U) e) := by
    constructor
    · intro h g he
      apply Subtype.ext
      apply Equiv.ext
      intro x
      obtain ⟨i, rfl⟩ := (col e).2 x
      have act (t : H) : (t : Perm U) (L i e) = L i ((t : Perm U) e) :=
        Equiv.congr_fun (Subgroup.mem_centralizer_iff.mp t.property (L i) ⟨i, rfl⟩).symm e
      rw [act, act]; exact congrArg (L i) he
    · intro x
      obtain ⟨i, hi⟩ := (col e).2 x
      exact ⟨⟨L i, memL i⟩, hi⟩
  have ran : (H : Set (Perm U)) = Set.range L := by
    ext p
    constructor
    · intro hp
      by_cases hu : Nonempty U
      · let e := Classical.choice hu
        obtain ⟨i, hi⟩ := (col e).2 (p e)
        exact ⟨i, congrArg Subtype.val ((ev e).1 (a₁ := ⟨L i, memL i⟩) (a₂ := ⟨p,hp⟩) hi)⟩
      · exact ⟨base, Equiv.ext fun x ↦ (hu ⟨x⟩).elim⟩
    · rintro ⟨i, rfl⟩; exact memL i
  refine ⟨H, ran, ?_, ?_, ev⟩
  · rintro ⟨p, hp⟩
    obtain ⟨i, rfl⟩ := ran ▸ (show p ∈ (H : Set _) from hp)
    apply Subtype.ext
    exact inv_eq_iff_mul_eq_one.mp (invL i)
  · rintro ⟨g,hg⟩ ⟨h,hh⟩
    obtain ⟨i,rfl⟩ := ran ▸ (show g ∈ (H : Set _) from hg)
    obtain ⟨j,rfl⟩ := ran ▸ (show h ∈ (H : Set _) from hh)
    exact Subtype.ext (commute i j)

/-- Exact order lemma, stated for a Latin square presented as row permutations. -/
theorem exact_order {U : Type*} [Fintype U] [Nonempty U] (f : U → Perm U)
    (latin : ∀ x, Bijective (fun i ↦ f i x))
    (rel : ∀ i j, Involutive (⇑((f j)⁻¹ * f i))) :
    ∃ k : ℕ, Fintype.card U = 2 ^ k := by
  classical
  let e : U := Classical.choice inferInstance
  obtain ⟨H, _, hs, _, hev⟩ := exact_regular_group f e latin rel
  obtain ⟨k, hk⟩ := card_pow_two_of_square_one hs
  exact ⟨k, by rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.ofBijective _ (hev e)), hk]⟩

end LatinStability713

#print axioms LatinStability713.exact_regular_group
#print axioms LatinStability713.exact_order
