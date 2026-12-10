import FormalConjecturesUtil

/-!
# Rounding a finite almost-closed set to a group

The equivalence relation on `N.E` is distance at most `N.D`. Products are rounded
in the ambient group before passing to classes. The gap is only required *inside*
`N.E`; in particular we never apply it directly to an unrounded product.
-/

namespace E713.Scale

universe u

/-- A bi-invariant pseudo-distance; distinct group elements may have distance zero. -/
structure BiDist (U : Type u) [Group U] where
  d : U → U → ℝ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  mul_left : ∀ a x y, d (a * x) (a * y) = d x y
  mul_right : ∀ a x y, d (x * a) (y * a) = d x y

namespace BiDist

variable {U : Type u} [Group U] (m : BiDist U)

theorem nonneg (x y : U) : 0 ≤ m.d x y := by
  linarith only [m.triangle x y x, m.self x, m.symm x y]

theorem d_mul_le (a b c e : U) : m.d (a * b) (c * e) ≤ m.d a c + m.d b e := by
  simpa only [m.mul_right, m.mul_left] using m.triangle (a * b) (c * b) (c * e)

theorem d_inv (x y : U) : m.d x⁻¹ y⁻¹ = m.d x y := calc
  m.d x⁻¹ y⁻¹ = m.d (x * x⁻¹) (x * y⁻¹) := (m.mul_left x _ _).symm
  _ = m.d ((x * x⁻¹) * y) ((x * y⁻¹) * y) := (m.mul_right y _ _).symm
  _ = m.d y x := by simp [mul_assoc]
  _ = m.d x y := m.symm _ _

theorem path_le (a b c e : U) : m.d a e ≤ m.d a b + m.d b c + m.d c e :=
  (m.triangle a c e).trans (add_le_add (m.triangle a b c) le_rfl)

end BiDist

/-- A finite inverse-closed set with identity, approximate multiplication and a gap
in its internal distances. No finiteness of the ambient group is required. -/
structure NearGroup {U : Type u} [Group U] (m : BiDist U) where
  E : Finset U
  D : ℝ
  D_nonneg : 0 ≤ D
  one_mem : (1 : U) ∈ E
  inv_mem : ∀ {x : U}, x ∈ E → x⁻¹ ∈ E
  gap : ∀ {x y : U}, x ∈ E → y ∈ E → m.d x y ≤ 10 * D → m.d x y ≤ D
  close_mul : ∀ {x y : U}, x ∈ E → y ∈ E → ∃ z ∈ E, m.d (x * y) z ≤ D

namespace NearGroup

variable {U : Type u} [Group U] {m : BiDist U} (N : NearGroup m)

/-- Distance at most `D` is transitive on the finite set by the gap. -/
def nearSetoid : Setoid ↥N.E where
  r x y := m.d x y ≤ N.D
  iseqv := {
    refl := fun x ↦ by simpa only [m.self] using N.D_nonneg
    symm := fun {x y} h ↦ by simpa only [m.symm (y : U) x] using h
    trans := fun {x y z} hxy hyz ↦ by
      apply N.gap x.2 z.2
      linarith only [m.triangle (x : U) y z, hxy, hyz, N.D_nonneg] }

/-- The type of rounded distance classes. -/
def K := Quotient N.nearSetoid

/-- Send a representative to its distance class. -/
def p (x : ↥N.E) : N.K := Quotient.mk N.nearSetoid x

theorem p_surjective : Function.Surjective N.p := Quotient.mk''_surjective

theorem p_eq_iff (x y : ↥N.E) : N.p x = N.p y ↔ m.d x y ≤ N.D := Quotient.eq

theorem p_eq_of_dist_le_four (x y : ↥N.E) (h : m.d x y ≤ 4 * N.D) : N.p x = N.p y :=
  (N.p_eq_iff x y).2 (N.gap x.2 y.2 (by linarith only [h, N.D_nonneg]))

/-- A chosen rounding of an ambient product. Its class is independent of the choice. -/
noncomputable def mulRep (x y : ↥N.E) : ↥N.E :=
  ⟨(N.close_mul x.2 y.2).choose, (N.close_mul x.2 y.2).choose_spec.1⟩

theorem dist_mulRep (x y : ↥N.E) : m.d ((x : U) * y) (N.mulRep x y) ≤ N.D :=
  (N.close_mul x.2 y.2).choose_spec.2

private theorem mulRep_dist (x y : ↥N.E) : m.d (N.mulRep x y) ((x : U) * y) ≤ N.D := by
  rw [m.symm]; exact N.dist_mulRep x y

/-- Changing both factors by at most `D` changes the two rounded products by at
most `4D` before applying the gap. -/
private theorem mulRep_congr {x x' y y' : ↥N.E} (hx : m.d x x' ≤ N.D) (hy : m.d y y' ≤ N.D) :
    m.d (N.mulRep x y) (N.mulRep x' y') ≤ N.D := by
  apply N.gap (N.mulRep x y).2 (N.mulRep x' y').2
  linarith only [m.path_le (N.mulRep x y) ((x : U) * y) ((x' : U) * y') (N.mulRep x' y'),
    N.mulRep_dist x y, m.d_mul_le (x : U) y x' y', hx, hy, N.dist_mulRep x' y', N.D_nonneg]

noncomputable instance instMul : Mul N.K :=
  ⟨Quotient.map₂' (N.mulRep) (fun _ _ hx _ _ hy ↦ N.mulRep_congr hx hy)⟩

instance instOne : One N.K := ⟨N.p ⟨1, N.one_mem⟩⟩

instance instInv : Inv N.K :=
  ⟨Quotient.map' (fun x : ↥N.E ↦ (⟨(x : U)⁻¹, N.inv_mem x.2⟩ : ↥N.E)) (by
    intro x y h
    change m.d (x : U)⁻¹ (y : U)⁻¹ ≤ N.D
    rw [m.d_inv]; exact h)⟩

@[simp] theorem p_one : N.p ⟨1, N.one_mem⟩ = 1 := rfl

@[simp] theorem p_inv (x : ↥N.E) : N.p ⟨(x : U)⁻¹, N.inv_mem x.2⟩ = (N.p x)⁻¹ := rfl

theorem p_mulRep (x y : ↥N.E) : N.p (N.mulRep x y) = N.p x * N.p y := rfl

/-- Even a candidate within `4D` of the unrounded product represents the product
class: it is within `5D` of the chosen representative, and *both* are in `E`. -/
theorem p_mul_of_dist_le_four (x y z : ↥N.E) (h : m.d ((x : U) * y) z ≤ 4 * N.D) :
    N.p x * N.p y = N.p z := by
  rw [← N.p_mulRep, N.p_eq_iff]
  apply N.gap (N.mulRep x y).2 z.2
  linarith only [m.triangle (N.mulRep x y) ((x : U) * y) z, N.mulRep_dist x y, h, N.D_nonneg]

theorem p_mul (x y z : ↥N.E) (h : m.d ((x : U) * y) z ≤ N.D) : N.p x * N.p y = N.p z :=
  N.p_mul_of_dist_le_four x y z (by linarith only [h, N.D_nonneg])

private theorem assoc_rep (x y z : ↥N.E) :
    (N.p x * N.p y) * N.p z = N.p x * (N.p y * N.p z) := by
  let a := N.mulRep x y
  let b := N.mulRep y z
  let c := N.mulRep x b
  change N.p a * N.p z = N.p c
  apply N.p_mul_of_dist_le_four
  -- Take the path `a*z → (x*y)*z = x*(y*z) → x*b → c`.
  have path := m.path_le ((a : U) * z) (((x : U) * y) * z) ((x : U) * b) c
  rw [m.mul_right, mul_assoc, m.mul_left] at path
  linarith only [path, N.mulRep_dist x y, N.dist_mulRep y z, N.dist_mulRep x b, N.D_nonneg]

/-- The rounded multiplication, identity and inversion form a group on the classes. -/
noncomputable instance instGroup : Group N.K := by
  apply Group.ofLeftAxioms
  · intro a b c
    obtain ⟨x, rfl⟩ := N.p_surjective a
    obtain ⟨y, rfl⟩ := N.p_surjective b
    obtain ⟨z, rfl⟩ := N.p_surjective c
    exact N.assoc_rep x y z
  · intro a
    obtain ⟨x, rfl⟩ := N.p_surjective a
    apply N.p_mul ⟨1, N.one_mem⟩ x x
    simpa only [one_mul, m.self] using N.D_nonneg
  · intro a
    obtain ⟨x, rfl⟩ := N.p_surjective a
    apply N.p_mul ⟨(x : U)⁻¹, N.inv_mem x.2⟩ x ⟨1, N.one_mem⟩
    simpa only [inv_mul_cancel, m.self] using N.D_nonneg

/-- Conversely, if `z` represents the product, the actual product is within `2D`
of `z` (one rounding error and one change of representative). -/
theorem dist_mul_le_two_of_p_mul_eq (x y z : ↥N.E) (h : N.p x * N.p y = N.p z) :
    m.d ((x : U) * y) z ≤ 2 * N.D := by
  have hz := (N.p_eq_iff (N.mulRep x y) z).1 ((N.p_mulRep x y).trans h)
  linarith only [m.triangle ((x : U) * y) (N.mulRep x y) z, N.dist_mulRep x y, hz]

noncomputable instance instFintype : Fintype N.K := by
  classical
  exact Fintype.ofSurjective N.p N.p_surjective

theorem card_K_le : Fintype.card N.K ≤ N.E.card := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_surjective N.p N.p_surjective

/-- A separated family in `E` gives a lower bound on the order of the rounded group. -/
theorem card_le_card_K_of_separated {ι : Type*} [Fintype ι] (f : ι → ↥N.E)
    (h : Pairwise fun i j ↦ N.D < m.d (f i) (f j)) : Fintype.card ι ≤ Fintype.card N.K := by
  apply Fintype.card_le_of_injective (N.p ∘ f)
  intro i j he
  by_contra hij
  exact (not_lt_of_ge ((N.p_eq_iff (f i) (f j)).1 he)) (h hij)

/-- A `4D`-cover by representatives in `E` gives an upper bound on the order. -/
theorem card_K_le_of_cover {ι : Type*} [Fintype ι] (f : ι → ↥N.E)
    (h : ∀ x : ↥N.E, ∃ i, m.d (f i) x ≤ 4 * N.D) : Fintype.card N.K ≤ Fintype.card ι := by
  apply Fintype.card_le_of_surjective (N.p ∘ f)
  intro k
  obtain ⟨x, rfl⟩ := N.p_surjective k
  obtain ⟨i, hi⟩ := h x
  exact ⟨i, N.p_eq_of_dist_le_four (f i) x hi⟩

end NearGroup

end E713.Scale
