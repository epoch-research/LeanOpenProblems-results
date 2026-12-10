import Submission.Lower.ConstructibleGL
import Submission.Lower.PrimePointBound

/-! Prime-field point counts for finite integer constructible descriptions. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Erdos571LowerAudit MvPolynomial Classical
open scoped BigOperators
attribute [local instance 2000] IntermediateField.algebra'

/-- Transporting the ambient field does not change the transcendence degree of a tuple. -/
theorem trdeg_range_map {F K L σ : Type} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (f : K →ₐ[F] L) (x : σ → K) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range (f ∘ x))) =
      Algebra.trdeg F (IntermediateField.adjoin F (Set.range x)) := by
  have h := ((IntermediateField.adjoin F (Set.range x)).equivMap f).trdeg_eq
  rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
  exact h.symm

/-- The closed-locus PC theorem with arbitrary finite coordinate labels. -/
theorem PC_index {σ : Type} [Fintype σ] {D : ℕ} (S : Finset (MvPolynomial σ ℤ))
    (hbound : ∀ (K : Type) [Field K] [CharZero K] (x : σ → K),
      (∀ f ∈ S, eval₂ (Int.castRingHom K) x f = 0) →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ (D : Cardinal)) :
    ∃ A P0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], P0 < p →
      (Finset.univ.filter fun x : σ → ZMod p =>
        ∀ f ∈ S, eval₂ (Int.castRingHom (ZMod p)) x f = 0).card ≤ A * p ^ D := by
  classical
  let e := Fintype.equivFin σ
  let T := S.image (MvPolynomial.rename e)
  have hT : ∀ (K : Type) [Field K] [CharZero K] (x : Fin (Fintype.card σ) → K),
      (∀ f ∈ T, eval₂ (Int.castRingHom K) x f = 0) →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ (D : Cardinal) := by
    intro K _ _ x hx
    have hh := hbound K (x ∘ e) (by
      intro f hf
      simpa only [eval₂_rename] using hx _ (Finset.mem_image.mpr ⟨f,hf,rfl⟩))
    have hr : Set.range (x ∘ e) = Set.range x := by simpa [Set.range_comp, e.surjective.range_eq]
    rwa [hr] at hh
  obtain ⟨A,P0,hP0⟩ := PC_finset T hT
  refine ⟨A,P0,fun p hp hl => ?_⟩
  apply le_trans _ (hP0 p hl)
  apply Finset.card_le_card_of_injOn (fun x => x ∘ e.symm)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    simpa [eval₂_rename, Function.comp_def] using hx g hg
  · intro x hx y hy hxy
    funext i
    simpa using congrFun hxy (e i)

/-- Closed equations obtained by adjoining an inverse for the inequation. -/
def closedBasic {σ : Type} (B : BasicPolynomialCondition ℤ σ) :
    Finset (MvPolynomial (σ ⊕ Unit) ℤ) := by
  classical
  exact insert (X (Sum.inr ()) * rename Sum.inl B.f - 1)
    (Finset.univ.image (fun i => rename Sum.inl (B.g i)))

@[simp] theorem closedBasic_iff {σ K : Type} [Field K]
    (B : BasicPolynomialCondition ℤ σ) (x : (σ ⊕ Unit) → K) :
    (∀ f ∈ closedBasic B, eval₂ (Int.castRingHom K) x f = 0) ↔
      (∀ i, eval₂ (Int.castRingHom K) (x ∘ Sum.inl) (B.g i) = 0) ∧
      x (Sum.inr ()) * eval₂ (Int.castRingHom K) (x ∘ Sum.inl) B.f = 1 := by
  classical
  simp [closedBasic, eval₂_rename, sub_eq_zero, and_comm]

theorem PC_basic {σ : Type} [Fintype σ] {D : ℕ} (B : BasicPolynomialCondition ℤ σ)
    (hbound : ∀ (K : Type) [Field K] [CharZero K] (x : σ → K),
      B.Holds (Int.castRingHom K) x →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ (D : Cardinal)) :
    ∃ A P0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], P0 < p →
      (Finset.univ.filter fun x : σ → ZMod p => B.Holds (Int.castRingHom (ZMod p)) x).card
        ≤ A * p ^ D := by
  classical
  have hdim (K : Type) [Field K] [CharZero K] (x : (σ ⊕ Unit) → K)
      (hx : ∀ f ∈ closedBasic B, eval₂ (Int.castRingHom K) x f = 0) :
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ (D : Cardinal) := by
    obtain ⟨hg,hu⟩ := (closedBasic_iff B x).mp hx
    have hf : eval₂ (Int.castRingHom K) (x ∘ Sum.inl) B.f ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hu
      exact zero_ne_one hu
    have hb := hbound K (x ∘ Sum.inl) ⟨hg,hf⟩
    let E := IntermediateField.adjoin ℚ (Set.range (x ∘ Sum.inl))
    have heval : eval₂ (Int.castRingHom K) (x ∘ Sum.inl) B.f ∈ E := by
      apply MvPolynomial.eval₂_mem
      · intro m hm
        exact E.intCast_mem _
      · intro i
        exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
    have hsub : IntermediateField.adjoin ℚ (Set.range x) ≤ E := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      rcases i with i | ⟨⟩
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
      · have hi : x (Sum.inr ()) = (eval₂ (Int.castRingHom K) (x ∘ Sum.inl) B.f)⁻¹ :=
          (mul_eq_one_iff_eq_inv₀ hf).mp hu
        rw [hi]
        exact E.inv_mem heval
    exact (trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion hsub).injective).trans hb
  obtain ⟨A,P0,hP0⟩ := PC_index (closedBasic B) hdim
  refine ⟨A,P0,fun p hp hl => ?_⟩
  apply le_trans _ (hP0 p hl)
  let lift : (σ → ZMod p) → ((σ ⊕ Unit) → ZMod p) := fun x =>
    Sum.elim x (fun _ => (eval₂ (Int.castRingHom (ZMod p)) x B.f)⁻¹)
  apply Finset.card_le_card_of_injOn lift
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [closedBasic_iff]
    exact ⟨hx.1, inv_mul_cancel₀ hx.2⟩
  · intro x hx y hy hxy
    funext i
    exact congrFun hxy (Sum.inl i)

/-- Fact PC for finite constructible unions. It is enough to bound geometric points
in algebraically closed characteristic-zero fields; arbitrary finite labels are allowed. -/
theorem PC_constructible {σ : Type} [Fintype σ] {D : ℕ}
    (S : PolynomialConstructible ℤ σ)
    (hbound : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : σ → K),
      S.Holds (Int.castRingHom K) x →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ (D : Cardinal)) :
    ∃ A P0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], P0 < p →
      (Finset.univ.filter fun x : σ → ZMod p => S.Holds (Int.castRingHom (ZMod p)) x).card
        ≤ A * p ^ D := by
  classical
  have hbound' (K : Type) [Field K] [CharZero K] (x : σ → K)
      (hx : S.Holds (Int.castRingHom K) x) :
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ (D : Cardinal) := by
    letI : Algebra ℚ (AlgebraicClosure K) := DivisionRing.toRatAlgebra
    let f : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
    have hh := hbound (AlgebraicClosure K) (f ∘ x) (by
      have h := (S.holds_comp_iff (Int.castRingHom K) f.toRingHom f.injective x).mpr hx
      have he : f.toRingHom.comp (Int.castRingHom K) =
          Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim _ _
      rwa [he] at h)
    rwa [trdeg_range_map f x] at hh
  have hpiece (B : BasicPolynomialCondition ℤ σ) (hB : B ∈ S) :=
    PC_basic B (fun K _ _ x hx => hbound' K x ⟨B,hB,hx⟩)
  choose A P0 hP0 using hpiece
  refine ⟨∑ B : S, A B B.property, ∑ B : S, P0 B B.property, fun p hp hl => ?_⟩
  let F (B : S) := Finset.univ.filter fun x : σ → ZMod p =>
    BasicPolynomialCondition.Holds B.val (Int.castRingHom (ZMod p)) x
  have heq : (Finset.univ.filter fun x : σ → ZMod p =>
      S.Holds (Int.castRingHom (ZMod p)) x) = Finset.univ.biUnion F := by
    ext x
    constructor
    · intro hx
      obtain ⟨B,hB,hxB⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨⟨B,hB⟩,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxB⟩⟩
    · intro hx
      obtain ⟨B,_,hxB⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,B.val,B.property,
        (Finset.mem_filter.mp hxB).2⟩
  rw [heq]
  calc
    _ ≤ ∑ B : S, (F B).card := Finset.card_biUnion_le
    _ ≤ ∑ B : S, A B B.property * p ^ D := Finset.sum_le_sum fun B _ =>
      hP0 B B.property p (lt_of_le_of_lt
        (Finset.single_le_sum (f := fun B : S => P0 B B.property)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)) hl)
    _ = _ := (Finset.sum_mul ..).symm

end Erdos571Proof.RootedPowerLower
