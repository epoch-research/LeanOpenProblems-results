import Submission.Proof.HeightContact
import Mathlib.Data.Set.Finite.Lattice

/-!
# A common projective change of affine coordinate

For `Genus.md`, the constant Möbius transformations `M_c(x) = 1 / (x - c)` suffice.
Choose a single `c` for a whole finite family and a whole finite set of places. It
avoids identically zero denominators as well as all bad local residues. No residue
field identifications or preselected simultaneous chart are assumed.
-/

namespace Audit104.Height
noncomputable section
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Subtracting a constant never creates or removes poles, including their orders. -/
@[simp] theorem Place.pole_sub_const (P : Place k F) (f : F) (c : k) :
    P.pole (f - algebraMap k F c) = P.pole f := by
  have h₁ := P.pole_sub_le_max f (algebraMap k F c)
  have h₂ := P.pole_add_le_max (f - algebraMap k F c) (algebraMap k F c)
  simp only [P.pole_const, Nat.zero_le, max_eq_left, sub_add_cancel] at h₁ h₂
  exact le_antisymm h₁ h₂

@[simp] theorem height_sub_const (f : F) (c : k) :
    height k (f - algebraMap k F c) = height k f := by simp only [height, Place.pole_sub_const]

theorem Place.contact_sub_const (P : Place k F) (f g : F) (c : k) :
    P.contact (f - algebraMap k F c) (g - algebraMap k F c) = P.contact f g := by
  rcases eq_or_ne f g with rfl | h
  · simp
  apply Int.ofNat_inj.mp
  rw [P.cast_contact ((sub_left_inj ..).not.mpr h), P.cast_contact h, P.pole_sub_const,
    P.pole_sub_const, sub_sub_sub_cancel_right]

/-- Inverting both functions in the affine API requires them to be *nonzero* in the field.
(The affine function `0⁻¹` is not the point at infinity.) -/
theorem Place.contact_inv (P : Place k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.contact f⁻¹ g⁻¹ = P.contact f g := by
  rcases eq_or_ne f g with rfl | h
  · simp
  have he : f⁻¹ - g⁻¹ = -(f - g) / (f * g) := by field_simp; ring
  apply Int.ofNat_inj.mp
  rw [P.cast_contact (inv_injective.ne h), P.cast_contact h, he,
    P.ord_div (neg_ne_zero.mpr (sub_ne_zero.mpr h)) (mul_ne_zero hf hg), P.ord_neg,
    P.ord_mul hf hg, P.pole_inv, P.pole_inv]
  have h₁ := P.ord_eq_zeroOrder_sub_pole f
  have h₂ := P.ord_eq_zeroOrder_sub_pole g
  omega

/-- The bad local residue, if any, is unique. Use the multiplicative valuation here to include
an identically vanishing denominator, whose totalized order would not detect it. -/
private theorem bad_subsingleton (P : Place k F) (f : F) :
    {c : k | P.valuation (f - algebraMap k F c) < 1}.Subsingleton := by
  intro c hc d hd
  by_contra hn
  have he : algebraMap k F (d - c) = (f - algebraMap k F c) - (f - algebraMap k F d) := by
    rw [map_sub]; abel
  have h := P.valuation.map_sub (f - algebraMap k F c) (f - algebraMap k F d)
  rw [← he, P.isTrivialOn.eq_one (d - c) (sub_ne_zero.mpr (Ne.symm hn))] at h
  exact (not_lt_of_ge h) (max_lt hc hd)

/-- A finite list of *functions* admits one affine chart finite at every listed place, with
no identically zero denominator (also when the list of places is empty). The chosen chart
has the same height globally and preserves every local contact, not just the sampled ones. -/
theorem exists_common_chart [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    (A : Finset F) (S : Finset (Place k F)) :
    ∃ c : k, (∀ f ∈ A, f ≠ algebraMap k F c) ∧
      (∀ f ∈ A, ∀ P ∈ S, 0 ≤ P.ord (f - algebraMap k F c)⁻¹) ∧
      (∀ f ∈ A, height k (f - algebraMap k F c)⁻¹ = height k f) ∧
      ∀ f ∈ A, ∀ g ∈ A, ∀ P : Place k F,
        P.contact (f - algebraMap k F c)⁻¹ (g - algebraMap k F c)⁻¹ = P.contact f g := by
  let B := {c : k | algebraMap k F c ∈ A} ∪
    ⋃ (f : A) (P : S), {c : k | P.1.valuation (f.1 - algebraMap k F c) < 1}
  have hB : B.Finite := (A.finite_toSet.preimage (algebraMap k F).injective.injOn).union
    (Set.finite_iUnion fun f ↦ Set.finite_iUnion fun P ↦ (bad_subsingleton P.1 f.1).finite)
  obtain ⟨c, hc⟩ := hB.exists_notMem
  have hne (f : F) (hf : f ∈ A) : f ≠ algebraMap k F c := fun h ↦
    hc (Or.inl (show algebraMap k F c ∈ A by rwa [← h]))
  refine ⟨c, hne, ?_, fun f _ ↦ by rw [height_inv, height_sub_const], ?_⟩
  · intro f hf P hP
    have hnot : ¬ P.valuation (f - algebraMap k F c) < 1 := fun h ↦ hc <| Or.inr <|
      Set.mem_iUnion_of_mem (⟨f, hf⟩ : A) (Set.mem_iUnion_of_mem (⟨P, hP⟩ : S) h)
    rw [P.valuation_lt_one_iff_ord_pos (sub_ne_zero.mpr (hne f hf))] at hnot
    rw [P.ord_inv]; omega
  · intro f hf g hg P
    rw [P.contact_inv (sub_ne_zero.mpr (hne f hf)) (sub_ne_zero.mpr (hne g hg)), P.contact_sub_const]

end
end Audit104.Height
