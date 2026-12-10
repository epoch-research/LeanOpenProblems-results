import Submission.NormalizedSheets
import Submission.JetSeparator

/-!
# Uniformly bounded interpolation on the isolated sheets of an affine system

The sheets of the selected minimal primes of any system of affine equations of degree ≤D
are isolated points of one specialized system over the generic parameter field.  The
bounded root selectors for that system interpolate all sheets, irrespective of the dimensions
of the unselected components.
-/

noncomputable section

namespace Erdos1083.FamilyInterpolation

open Module MvPolynomial NormField GenericFiber

variable {K J : Type*} [Field K] {d r : ℕ}
variable [Fintype J] (P : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (P j).IsPrime]
variable (c : Fin r → Fin d → K)

private theorem exists_basis (hc : LinearIndependent K c) :
    ∃ b : Basis (Fin r ⊕ Fin (d-r)) K (Fin d → K), ∀ j, b (.inl j) = c j := by
  classical
  let H := Basis.sumExtendIndex hc
  let b := Basis.sumExtend hc
  have : Finite H := finite_hidden_index c hc
  let := Fintype.ofFinite H
  have hd := card_complement b
  simp only [Fintype.card_fin] at hd
  change d = r + Fintype.card H at hd
  let e : H ≃ Fin (d-r) := Fintype.equivFinOfCardEq (by omega)
  refine ⟨b.reindex (Equiv.sumCongr (Equiv.refl _) e), ?_⟩
  intro j
  simp [b]

local notation "Fpar" => rational (Fin r) K
local notation "Param" => MvPolynomial (Fin r) K

variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra (rational (Fin r) K) Ω]
variable [IsScalarTower K (rational (Fin r) K) Ω]

abbrev params := rationalBaseMap (F := Fpar) (G := Ω) (ι := Fin r) (K := K)

theorem params_independent : AlgebraicIndependent K (params (K := K) (r := r) Ω ∘ X) := by
  apply (algebraicIndependent_X _ K).map'
  exact (algebraMap Fpar Ω).injective.comp (IsFractionRing.injective Param Fpar)

local notation "β" => params (r := r) (K := K) Ω

/-- Explicit certificate for the sheets of a simultaneously normalized component family. -/
structure SheetData (m : ℕ) where
  /-- Rows of the invertible linear coordinate change (visible followed by transverse). -/
  b : Basis (Fin r ⊕ Fin (d-r)) K (Fin d → K)
  visibleRow : ∀ j, b (.inl j) = c j
  /-- The component on which the sheet is generic. -/
  component : Fin (sumDegree P c) → J
  /-- Embedding giving the marked generic point of that component. -/
  e : ∀ i, funcField K (P (component i)) →ₐ[K] Ω
  /-- The common generic values of the visible coordinates of every sheet. -/
  visible : ∀ i j, rowValue (e i ∘ fracCoord K (P (component i))) (b (.inl j)) = β (X j)
  /-- Selector polynomial in the transverse coordinates, with its uniform degree bound. -/
  δ : Fin (sumDegree P c) → MvPolynomial (Fin (d-r)) Ω
  degree : ∀ i, (δ i).totalDegree ≤ m
  self : ∀ i, aeval (fiberPoint b (e i ∘ fracCoord K (P (component i)))) (δ i) = 1
  other : ∀ i j, i ≠ j → aeval (fiberPoint b (e j ∘ fracCoord K (P (component j)))) (δ i) = 0

/-- The bounded selector certificate exists for any selected collection of distinct minimal
primes and any common finite projection. Equations need neither be radical nor equidimensional. -/
theorem nonempty_sheetData {γ : Type*} [Fintype γ] [Nonempty J] [CharZero K]
    [IsAlgClosed Ω] [Algebra.IsIntegral Fpar Ω]
    (hinj : Function.Injective P) (hp : ∀ j, FiniteProjection c (fracCoord K (P j)))
    (G : γ → MvPolynomial (Fin d) K) (D : ℕ) (hD : ∀ i, (G i).totalDegree ≤ D)
    (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes) :
    Nonempty (SheetData P c Ω (d*D)) := by
  classical
  let j : J := Classical.arbitrary _
  have hci := independent_rows c (fracCoord K (P j)) (hp j).basis.1
  obtain ⟨b,hb⟩ := exists_basis c hci
  obtain ⟨Cpt,e,inj,hbase⟩ := exists_normalized_sheets P c hinj hp Ω
  let x i := e i ∘ fracCoord K (P (Cpt i))
  let z i := fiberPoint b (x i)
  have vis i j' : rowValue (x i) (b (.inl j')) = β (X j') := by
    rw [hb, rowValue_eq_sum]; exact hbase _ _
  have iz : Function.Injective z := fun i l h ↦
    inj (fiberPoint_injectiveOn b β (vis i) (vis l) h)
  let G' := chart b β ∘ G
  let I' := Ideal.span (Set.range G')
  have hi i : vanishingIdeal Ω {z i} ∈ I'.minimalPrimes := by
    have h := genericChart_point_minimalPrime b β Fpar rfl (x i) (vis i)
      (I := Ideal.span (Set.range G)) (by rw [sheetKernel K _ (e i)]; exact hmin _)
    have hm : (Ideal.span (Set.range G)).map (chart b β).toRingHom = I' := by
      rw [Ideal.map_span]
      change Ideal.span _ = Ideal.span (Set.range _)
      congr 1
      exact (Set.range_comp _ _).symm
    rw [hm] at h
    exact h
  have hz (i) : z i ∈ zeroLocus Ω I' := by
    exact mem_zeroLocus_iff.mpr (fun p hp' ↦ (mem_vanishingIdeal_singleton_iff _ _).mp ((hi i).le hp'))
  have hd (i) : (G' i).totalDegree ≤ D := (chart_degree b β _).trans (hD i)
  choose δ hδ hself hoth using fun i ↦ Jets.bounded_separator_of_isolated G' D hd (hi i)
  refine ⟨⟨b,hb,Cpt,e,vis,δ,fun i ↦ ?_,fun i ↦ ?_,fun i l h ↦ ?_⟩⟩
  · simpa using (hδ i).trans <| Nat.mul_le_mul_right D (by simp)
  · simpa only [aeval_eq_eval] using hself i
  · simpa only [aeval_eq_eval] using hoth i _ (hz l) (iz.ne h.symm)

end Erdos1083.FamilyInterpolation
