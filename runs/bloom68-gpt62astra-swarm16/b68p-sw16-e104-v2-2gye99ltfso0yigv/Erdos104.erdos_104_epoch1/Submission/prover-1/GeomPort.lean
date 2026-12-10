import Submission.ClineTypes
namespace Erdos104.GeomPort
open Filter Polynomial ClineFold
open scoped PowerSeries
noncomputable section
abbrev Poly := ℂ[X][X]
abbrev T := FractionRing (MvPolynomial (Fin 2) ℂ)
abbrev L := AlgebraicClosure T
def u (i : Fin 2) : L := algebraMap T L (algebraMap _ T (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ))
def α (t : ℝ) : ℂ := (1-(t:ℂ)*Complex.I)/2
def β (t : ℝ) : ℂ := (1+(t:ℂ)*Complex.I)/2
def read (t : ℝ) (xs : Fin 3 → L) (j : Fin 3) : L :=
  algebraMap ℂ L (α t)*(u 0+xs j) + algebraMap ℂ L (β t)*(u 1+(xs j)⁻¹)
def contact (f : Poly) (h : L) : Prop := h≠0 ∧ f.eval₂ (aeval (u 0+h)).toRingHom (u 1+h⁻¹) = 0
def Arc (i : Fin 3) (H : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : IsAlgClosed K) (s : Fin 3 → K⟦X⟧),
    MvPolynomial.aeval s H = 0 ∧ (∀j, Transcendental ℂ (PowerSeries.constantCoeff (s j))) ∧
    PowerSeries.coeff 1 (s i) ≠ 0 ∧ ∀j, j ≠ i → PowerSeries.coeff 1 (s j) = 0
def HighLaw : Prop := ∀ (f : Fin 3 → Poly), (∀ i, Irreducible (f i)) →
    (∀ i, 0 < (f i).natDegree) → (∀ i n, ((f i).coeff n).natDegree ≤ (f i).natDegree) →
    (∀ i j, Associated (f i) (f j) → f i = f j) → ∀ l, 2 ≤ (f l).natDegree →
    ∃ i, 2 ≤ (f i).natDegree ∧ ∀ᶠ t : ℝ in cofinite, ∀ xs : Fin 3 → L,
      Function.Injective xs → (∀j, contact (f j) (xs j)) → ∀ d : L,
      contact (f i) d → (∀j, xs j ≠ d) → ∀ H, MvPolynomial.aeval (read t xs) H = 0 → Arc i H
def ClineLaw : Prop := ∀ (g : Fin 3 → Cline), (∀j, Good (g j)) → ∀ (i : Fin 3) (sg : ℝ),
    (sg = 1 ∨ sg = -1) → (∀j, j ≠ i → g j ≠ g i ∧ Separate (g i) sg (g j)) →
    ∀ (t : ℝ), (∀j, ScalarGood (α t) (β t) (g j)) → ∀ xs : Fin 3 → L, Function.Injective xs →
    (∀j, xs j ≠ 0) → (∀j, let v := ClineFold.coeff (g j) (u 0) (u 1);
      v.1*(xs j)^2+v.2.1*xs j+v.2.2=0) → ∀ H, MvPolynomial.aeval (read t xs) H = 0 → Arc i H
end
end Erdos104.GeomPort
