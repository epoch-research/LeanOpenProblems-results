import Submission.PrimeRadicalsEval

/-!
# Private primes and squareclass independence

`isDomain_of_private` completes the interface of `PrimeRadicalsTower` and
`PrimeRadicalsEval`. An odd valuation at a private prime rules out rational
squares of all nonempty subproducts. Signs of the radicands are unrestricted.
-/

namespace PrimeRadicals

variable {m : ℕ}

/-- A prime private to each radicand, occurring there to odd order.
The private primes themselves need not be odd. -/
def PrivatePrimes (s : Fin m → ℤ) : Prop :=
  ∀ i, ∃ p : ℕ, p.Prime ∧ Odd (padicValInt p (s i)) ∧ ∀ j, j ≠ i → ¬ (p : ℤ) ∣ s j

theorem PrivatePrimes.ne_zero {s : Fin m → ℤ} (h : PrivatePrimes s) (i : Fin m) : s i ≠ 0 := by
  obtain ⟨p, _, hp, _⟩ := h i
  intro hi
  simp [hi] at hp

private theorem val_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (f : ι → ℚ) (hf : ∀ i, f i ≠ 0)
    (I : Finset ι) : padicValRat p (∏ i ∈ I, f i) = ∑ i ∈ I, padicValRat p (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      padicValRat.mul (hf i) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hf j), ih]

/-- The odd valuation detects a chosen member of any nonempty subproduct. -/
theorem PrivatePrimes.independent {s : Fin m → ℤ} (h : PrivatePrimes s) : Independent s := by
  intro I hI hs
  obtain ⟨i, hi⟩ := hI
  obtain ⟨p, hp, hodd, hprivate⟩ := h i
  let : Fact p.Prime := ⟨hp⟩
  have hv : padicValRat p (∏ j ∈ I, (s j : ℚ)) = (padicValInt p (s i) : ℤ) := by
    rw [val_prod p (fun j ↦ (s j : ℚ)) (fun j ↦ Int.cast_ne_zero.mpr (h.ne_zero j))]
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj ↦ ?_), padicValRat.of_int]
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (hprivate j hj), Nat.cast_zero]
  obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [hw, padicValRat.pow] at hv
  obtain ⟨v, hv'⟩ := hodd
  omega

/-- The domain instance for private-prime data. -/
theorem isDomain_of_private (s : Fin m → ℤ) (h : PrivatePrimes s) : IsDomain (Order s) :=
  isDomain_of_independent s h.independent

/-- Adapter for natural slopes of valuation one, with arbitrary signs. The
three prime hypotheses can be passed directly as `h.prime h.valuation h.exclusive`
from a `PrimeSigns.PrivatePrimes a ℓ` witness (no import of that file required). -/
theorem privatePrimes_signed_nat (a ℓ : Fin m → ℕ) (σ : Fin m → ℤ)
    (hℓ : ∀ i, (ℓ i).Prime) (hv : ∀ i, (a i).factorization (ℓ i) = 1)
    (hex : ∀ {i j}, i ≠ j → ¬ ℓ i ∣ a j) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    PrivatePrimes (fun i ↦ σ i * (a i : ℤ)) := by
  intro i
  refine ⟨ℓ i, hℓ i, ?_, fun j hj ↦ ?_⟩
  · have hval : padicValNat (ℓ i) (a i) = 1 := (Nat.factorization_def _ (hℓ i)).symm.trans (hv i)
    rcases hσ i with hs | hs <;> simp [hs, padicValInt, hval]
  · have hn : ¬ (ℓ i : ℤ) ∣ (a j : ℤ) := by exact_mod_cast hex (Ne.symm hj)
    rcases hσ j with hs | hs <;> simpa [hs] using hn

/-- Matching Legendre signs make all the signed radicands nonzero squares for
primes `p ≡ 3 mod 4`. -/
theorem signed_nonzero_square (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (a σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (h : legendreSym p a = σ) :
    ((σ * a : ℤ) : ZMod p) ≠ 0 ∧ IsSquare ((σ * a : ℤ) : ZMod p) := by
  have hone : legendreSym p (σ * a) = 1 := by
    rcases hσ with rfl | rfl
    · simpa using h
    · have hneg : legendreSym p (-1) = -1 := by
        apply (legendreSym.eq_neg_one_iff p).mpr
        simpa only [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff, not_not] using hp
      rw [legendreSym.mul, hneg, h]
      decide
  have hn : ((σ * a : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    rw [(legendreSym.eq_zero_iff p _).mpr hz] at hone
    exact zero_ne_one hone
  exact ⟨hn, (legendreSym.eq_one_iff p hn).mp hone⟩

/-- Specialization for a whole signed list, in the form supplied by a Legendre sign class. -/
theorem exists_zmod_hom_of_signs (a : Fin m → ℕ) (σ : Fin m → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (h : ∀ i, legendreSym p (a i) = σ i) : Nonempty (Order (fun i ↦ σ i * (a i : ℤ)) →+* ZMod p) :=
  exists_zmod_hom _ p (fun i ↦ (signed_nonzero_square p hp _ _ (hσ i) (h i)).2)

/-- Existential interface for consumers that do not want to name the tower.
The same ring, basis and generators work simultaneously for all primes. -/
theorem exists_separator_order {m : ℕ} (s : Fin m → ℤ) (h : Independent s) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O)
      (b : Module.Basis (Fin (2 ^ m)) ℤ O) (w : Fin m → O),
      (∀ i, w i ^ 2 = (s i : O)) ∧
      (∀ p : ℕ, (∀ i, IsSquare (s i : ZMod p)) → Nonempty (O →+* ZMod p)) ∧
      ∀ (q : ℕ) [Fact q.Prime], primeBound s < q →
        ∃ E : Fin (2 ^ m) → O →+* GaloisField q 2,
          ∀ x : O, (∀ i, E i x = 0) → ∀ k, (q : ℤ) ∣ b.repr x k := by
  exact ⟨Order s, inferInstance, isDomain_of_independent s h, basis s, root s, root_sq s,
    exists_zmod_hom s, fun q _ hq ↦ exists_coeff_evals s h.ne_zero q hq⟩

end PrimeRadicals
