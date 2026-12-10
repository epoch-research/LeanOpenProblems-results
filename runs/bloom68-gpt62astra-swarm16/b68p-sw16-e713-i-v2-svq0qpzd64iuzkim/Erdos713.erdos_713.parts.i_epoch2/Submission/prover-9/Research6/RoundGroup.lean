import Submission.Research6.Dist

/-!
# A finite group of rounded elements

On a finite set `S` with a distance gap, being within `t` is an equivalence
relation. Multiplying in the ambient group and then rounding back into `S`
gives a genuine group operation on the equivalence classes. The point of the
gap is that even after four errors of size `t`, two elements of `S` must
still be in the same class.
-/

namespace Erdos713.Stability

universe u
variable {G : Type u} [Group G]

/-- Bi-invariance lets us bound errors in the two factors separately. -/
theorem BiDist.d_mul_le (D : BiDist G) (a b x y : G) :
    D.d (a * b) (x * y) ≤ D.d a x + D.d b y := by
  calc
    _ ≤ D.d (a * b) (x * b) + D.d (x * b) (x * y) := D.tri _ _ _
    _ = _ := by rw [D.right, D.left]

/-- Inversion preserves a bi-invariant distance. -/
@[simp] theorem BiDist.d_inv_inv (D : BiDist G) (a b : G) :
    D.d a⁻¹ b⁻¹ = D.d a b := by
  calc
    _ = D.d (a * a⁻¹) (a * b⁻¹) := (D.left a _ _).symm
    _ = D.d ((a * a⁻¹) * b) ((a * b⁻¹) * b) := (D.right b _ _).symm
    _ = D.d b a := by simp
    _ = _ := D.symm _ _

private structure RoundHyp (D : BiDist G) (S : Finset G) (t : ℝ) : Prop where
  one_mem : (1 : G) ∈ S
  inv_mem : ∀ g ∈ S, g⁻¹ ∈ S
  gap : ∀ g ∈ S, ∀ h ∈ S, D.d g h ≤ t ∨ 1 - t ≤ D.d g h
  mul_close : ∀ g ∈ S, ∀ h ∈ S, ∃ k ∈ S, D.d k (g * h) ≤ t
  nonneg : 0 ≤ t
  small : t ≤ 1 / 16

namespace RoundHyp

variable {D : BiDist G} {S : Finset G} {t : ℝ} (H : RoundHyp D S t)
include H

private theorem close_of_le_four {x y : S} (h : D.d x y ≤ 4 * t) : D.d x y ≤ t := by
  rcases H.gap x x.property y y.property with hnear | hfar
  · exact hnear
  · linarith only [h, hfar, H.small]

/-- The intermediate point `z` need not be in `S`. Only the endpoints need
belong to `S` to use the gap. -/
private theorem close_via {x y : S} (z : G) (h : D.d x z + D.d y z ≤ 4 * t) :
    D.d x y ≤ t := by
  apply H.close_of_le_four
  have htri := D.tri x z y
  rw [D.symm z y] at htri
  exact htri.trans h

private def closeSetoid : Setoid S where
  r x y := D.d x y ≤ t
  iseqv := {
    refl := fun x => by simpa only [D.refl] using H.nonneg
    symm := fun {x y} h => (D.symm y x).trans_le h
    trans := fun {x y z} hxy hyz => H.close_of_le_four (by
      linarith only [D.tri x y z, hxy, hyz, H.nonneg])
  }

private theorem exists_prod (x y : S) : ∃ k : S, D.d k (x.val * y.val) ≤ t := by
  obtain ⟨k, hk, hd⟩ := H.mul_close x x.property y y.property
  exact ⟨⟨k, hk⟩, hd⟩

private noncomputable def prod (x y : S) : S := (H.exists_prod x y).choose

private theorem prod_close (x y : S) : D.d (H.prod x y) (x.val * y.val) ≤ t :=
  (H.exists_prod x y).choose_spec

private theorem prod_to_mul (x y : S) (a b : G) :
    D.d (H.prod x y) (a * b) ≤ t + (D.d x a + D.d y b) :=
  (D.tri _ (x.val * y.val) _).trans (add_le_add (H.prod_close x y) (D.d_mul_le _ _ _ _))

private theorem prod_congr {x x' y y' : S} (hx : D.d x x' ≤ t) (hy : D.d y y' ≤ t) :
    D.d (H.prod x y) (H.prod x' y') ≤ t := by
  apply H.close_via (x'.val * y'.val)
  linarith only [H.prod_to_mul x y x' y', H.prod_close x' y', hx, hy]

/-- Both parenthesizations are within `2*t` of the same ambient triple product. -/
private theorem prod_assoc_close (x y z : S) :
    D.d (H.prod (H.prod x y) z) (H.prod x (H.prod y z)) ≤ t := by
  apply H.close_via (x.val * (y.val * z.val))
  have hl := H.prod_to_mul (H.prod x y) z (x.val * y.val) z
  have hr := H.prod_to_mul x (H.prod y z) x (y.val * z.val)
  rw [mul_assoc, D.refl, add_zero] at hl
  rw [D.refl, zero_add] at hr
  linarith only [hl, hr, H.prod_close x y, H.prod_close y z]

private theorem close_to_prod {x y k : S} (hk : D.d k (x.val * y.val) ≤ t) :
    D.d k (H.prod x y) ≤ t := by
  apply H.close_via (x.val * y.val)
  linarith only [hk, H.prod_close x y, H.nonneg]

@[instance_reducible] private noncomputable def quotientGroup : Group (Quotient H.closeSetoid) := by
  let invRep (x : S) : S := ⟨x.val⁻¹, H.inv_mem x x.property⟩
  letI : One (Quotient H.closeSetoid) := ⟨Quotient.mk _ ⟨1, H.one_mem⟩⟩
  letI : Inv (Quotient H.closeSetoid) := ⟨Quotient.map invRep fun x y h => by
    change D.d x.val⁻¹ y.val⁻¹ ≤ t
    rw [D.d_inv_inv]
    exact h⟩
  letI : Mul (Quotient H.closeSetoid) :=
    ⟨Quotient.map₂ H.prod fun _ _ hx _ _ hy => H.prod_congr hx hy⟩
  apply Group.ofLeftAxioms
  · intro a b c
    exact Quotient.inductionOn₃ a b c fun x y z =>
      Quotient.sound (s := H.closeSetoid) (H.prod_assoc_close x y z)
  · intro a
    refine Quotient.inductionOn a fun x => Quotient.sound (s := H.closeSetoid) ?_
    change D.d (H.prod ⟨1, H.one_mem⟩ x) x ≤ t
    simpa only [one_mul] using H.prod_close ⟨1, H.one_mem⟩ x
  · intro a
    refine Quotient.inductionOn a fun x => Quotient.sound (s := H.closeSetoid) ?_
    change D.d (H.prod (invRep x) x) 1 ≤ t
    simpa only [invRep, inv_mul_cancel] using H.prod_close (invRep x) x

end RoundHyp

/-- A finite group obtained by rounding `S`. The projection need not be a
homomorphism from `S` (which need not be a group). Instead `map_mul` says
that *every* allowed rounding of a product gives the group product. -/
structure RoundedGroup (D : BiDist G) (S : Finset G) (t : ℝ) where
  Γ : Type u
  [group : Group Γ]
  [fintype : Fintype Γ]
  π : S → Γ
  surjective : Function.Surjective π
  eq_iff (g h : S) : π g = π h ↔ D.d g.val h.val ≤ t
  map_one (h1 : (1 : G) ∈ S) : π ⟨1, h1⟩ = 1
  map_inv (g : S) (hi : g.val⁻¹ ∈ S) : π ⟨g.val⁻¹, hi⟩ = (π g)⁻¹
  map_mul (g h k : S) (hk : D.d k.val (g.val * h.val) ≤ t) : π k = π g * π h
  mul_rep (g h : S) : ∃ k : S, π k = π g * π h ∧ D.d k.val (g.val * h.val) ≤ t

attribute [instance] RoundedGroup.group RoundedGroup.fintype
attribute [simp] RoundedGroup.map_one RoundedGroup.map_inv

/-- Construct the rounded group as the quotient of `S` by distance at most `t`.
The ambient group need not be finite and its distance need not separate points. -/
noncomputable def roundGroup (D : BiDist G) (S : Finset G) (t : ℝ)
    (h1 : (1 : G) ∈ S) (hinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgap : ∀ g ∈ S, ∀ h ∈ S, D.d g h ≤ t ∨ 1 - t ≤ D.d g h)
    (hmul : ∀ g ∈ S, ∀ h ∈ S, ∃ k ∈ S, D.d k (g * h) ≤ t)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 16) : RoundedGroup D S t := by
  classical
  let H : RoundHyp D S t := ⟨h1, hinv, hgap, hmul, ht0, ht⟩
  exact {
    Γ := Quotient H.closeSetoid
    group := H.quotientGroup
    fintype := Fintype.ofSurjective (Quotient.mk H.closeSetoid) Quotient.mk_surjective
    π := Quotient.mk H.closeSetoid
    surjective := Quotient.mk_surjective
    eq_iff := fun _ _ => Quotient.eq
    map_one := fun _ => rfl
    map_inv := fun _ _ => rfl
    map_mul := fun _ _ _ hk => Quotient.sound (s := H.closeSetoid) (H.close_to_prod hk)
    mul_rep := fun g h => ⟨H.prod g h, rfl, H.prod_close g h⟩
  }

namespace RoundedGroup

variable {D : BiDist G} {S : Finset G} {t : ℝ} (R : RoundedGroup D S t)

/-- Any representative of the group product, not just the one chosen when
rounding, is within `2*t` of the ambient product. -/
theorem dist_le_of_map_mul {g h k : S} (hk : R.π k = R.π g * R.π h) :
    D.d k.val (g.val * h.val) ≤ 2 * t := by
  obtain ⟨k', he, hd⟩ := R.mul_rep g h
  have hnear := (R.eq_iff k k').mp (hk.trans he.symm)
  linarith only [D.tri k k' (g.val * h.val), hnear, hd]

/-- Rounding cannot increase cardinality. -/
theorem card_le : Fintype.card R.Γ ≤ S.card := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_surjective R.π R.surjective

end RoundedGroup

end Erdos713.Stability
