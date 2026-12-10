import Submission.Proof.SeedSeparatorField
import Submission.Proof.SpanWallBasis

/-! # The common pole envelope of the monomial basis on the given seed field -/
namespace Audit104.SeedSeparator
noncomputable section
open MvPolynomial Module Audit104.Height Audit104.SpanWall
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

variable (k) in
/-- Placewise maximum, with empty supremum zero. -/
def seedDiv {h : ℕ} (s : Fin h → F) : Div k F := Finset.univ.sup (fun i ↦ poleDiv k (s i))

theorem degree_seedDiv_le {h : ℕ} (s : Fin h → F) :
    (seedDiv k s).degree ≤ ∑ i, height k (s i) := by
  calc
    _ ≤ (∑ i, poleDiv k (s i)).degree := Finsupp.degree_mono (Finset.sup_le fun i hi ↦
      Finset.single_le_sum (f := fun j ↦ poleDiv k (s j)) (fun _ _ ↦ bot_le) hi)
    _ = _ := by simp

omit [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F] in
private theorem pole_prod_le {ι : Type*} (P : Place k F) (t : Finset ι) (x : ι → F) :
    P.pole (∏ i ∈ t, x i) ≤ ∑ i ∈ t, P.pole (x i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (P.pole_const (1 : k)).le
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (pole_mul_le ..).trans (Nat.add_le_add_left ih _)

/-- A degree-`a` monomial as an element of SpanWall's actual pole-bounded space. -/
theorem boundedValue_mem_L {h a : ℕ} {s : Fin h → F} {x : F} (hx : x ∈ boundedValues s a) :
    x ∈ L (a • seedDiv k s) := by
  obtain ⟨m, rfl⟩ := hx
  intro P
  calc
    _ ≤ ∑ i, P.pole ((s i) ^ m.1 i) := pole_prod_le P _ _
    _ ≤ ∑ i, m.1 i * seedDiv k s P := by
      simp only [pole_pow]
      exact Finset.sum_le_sum (fun i hi ↦ Nat.mul_le_mul_left _ <|
        show poleDiv k (s i) P ≤ seedDiv k s P from
          (Finset.le_sup (f := fun j ↦ poleDiv k (s j)) hi : _ ≤ seedDiv k s) P)
    _ ≤ _ := by rw [← Finset.sum_mul, Finsupp.nsmul_apply, nsmul_eq_mul]; exact Nat.mul_le_mul_right _ m.2

/-- Over the actual `RatFunc k` clock, with `a = h(D-1)`, the basis consists
of seed monomials and its simultaneous pole divisor is at most `a B`, where
`B` is the placewise seed maximum. No heights of equation coefficients occur. -/
theorem exists_pole_basis {ι Ω : Type*} [Fintype ι] [Field Ω] [IsAlgClosed Ω] [Algebra (RatFunc k) Ω]
    {h D : ℕ} (f : ι → Poly h (RatFunc k)) (hd : ∀ l, (f l).totalDegree ≤ D) (s : Fin h → F)
    (hg : IntermediateField.adjoin (RatFunc k) (Set.range s) = ⊤)
    (hiso : ∀ e : F →ₐ[RatFunc k] Ω, IsIsolatedRoot (fun l ↦ map (algebraMap (RatFunc k) Ω) (f l))
      (fun i ↦ e (s i))) :
    ∃ b : Basis (Fin (finrank (RatFunc k) F)) (RatFunc k) F,
      (∀ i, b i ∈ boundedValues s (h * (D-1))) ∧
      basisDiv b ≤ (h * (D-1)) • seedDiv k s ∧
      (basisDiv b).degree ≤ (h * (D-1)) * ∑ i, height k (s i) := by
  obtain ⟨b,hb⟩ := exists_monomial_basis f hd s hg hiso
  have hB : basisDiv b ≤ (h * (D-1)) • seedDiv k s := Finset.sup_le (fun i _ ↦ boundedValue_mem_L (hb i))
  refine ⟨b,hb,hB,(Finsupp.degree_mono hB).trans ?_⟩
  rw [map_nsmul, nsmul_eq_mul]; exact Nat.mul_le_mul_left _ (degree_seedDiv_le s)

end
end Audit104.SeedSeparator
