import Submission.Quadratic
import Submission.NormalForm

/-!
# An exact integer-arithmetic criterion

The positive natural weight is unrestricted: it is not assumed to be one or
squarefree. Thus this criterion includes every real-plane configuration, not
only configurations with rational coordinates. It is an equivalent formulation,
not a proof of existence or nonexistence for arbitrary cardinality.
-/

namespace Support

/-- A purely integer-arithmetic certificate for the required configuration. -/
def IntegerCertificate (n : ℕ) : Prop :=
  ∃ (D : ℕ) (x y : Fin n → ℤ) (r : Fin n → Fin n → ℤ),
    0 < D ∧
    (∀ i j, (x i - x j) ^ 2 + (D : ℤ) * (y i - y j) ^ 2 = r i j ^ 2) ∧
    (∀ i j, 0 ≤ r i j) ∧
    Function.Injective (fun i => (x i, y i)) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0) ∧
    (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      weightedCircle (D : ℤ) x y i j k l ≠ 0)

/-- Restriction of the index set preserves an arithmetic certificate. -/
theorem IntegerCertificate.mono {m n : ℕ} (h : IntegerCertificate n) (hm : m ≤ n) :
    IntegerCertificate m := by
  obtain ⟨D, x, y, r, hD, hsq, hpos, hinj, horient, hcircle⟩ := h
  let f : Fin m → Fin n := Fin.castLE hm
  have hf : Function.Injective f := Fin.castLE_injective hm
  refine ⟨D, x ∘ f, y ∘ f, fun i j => r (f i) (f j), hD,
    fun i j => hsq (f i) (f j), fun i j => hpos (f i) (f j), ?_, ?_, ?_⟩
  · intro i j hij
    exact hf (hinj hij)
  · intro i j k hij hjk hik
    exact horient (f i) (f j) (f k)
      (fun h => hij (hf h)) (fun h => hjk (hf h)) (fun h => hik (hf h))
  · intro i j k l hij hik hil hjk hjl hkl
    exact hcircle (f i) (f j) (f k) (f l)
      (fun h => hij (hf h)) (fun h => hik (hf h)) (fun h => hil (hf h))
      (fun h => hjk (hf h)) (fun h => hjl (hf h)) (fun h => hkl (hf h))

/-- A small certificate handles the cardinalities for which no anchor triple exists. -/
theorem integerCertificate_two : IntegerCertificate 2 := by
  refine ⟨1, ![0, 1], ![0, 0], ![![0, 1], ![1, 0]], ?_⟩
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  decide

/-- Arithmetic certificates realize actual Euclidean configurations. -/
theorem IntegerCertificate.exists_configuration {n : ℕ} (h : IntegerCertificate n) :
    ∃ S : Set Plane, Configuration S n := by
  obtain ⟨D, x, y, r, hD, hsq, hpos, hinj, horient, hcircle⟩ := h
  exact exists_configuration_of_quadratic D hD x y r hsq hpos hinj horient hcircle

/-- Every configuration admits an integer-arithmetic certificate of the same size. -/
theorem Configuration.integerCertificate {S : Set Plane} {n : ℕ}
    (h : Configuration S n) : IntegerCertificate n := by
  by_cases hn : 3 ≤ n
  · exact NormalForm.configuration_arithmetic h hn
  · exact integerCertificate_two.mono (by omega)

/-- Exact equivalence, including cardinalities zero, one, and two. -/
theorem exists_configuration_iff_integerCertificate (n : ℕ) :
    (∃ S : Set Plane, Configuration S n) ↔ IntegerCertificate n := by
  constructor
  · rintro ⟨S, hS⟩
    exact hS.integerCertificate
  · exact IntegerCertificate.exists_configuration

end Support
