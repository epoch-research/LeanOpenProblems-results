import Submission.AdaptiveColors172

/-! Finite residue data at support-selected primes. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace SelectedPrime172
universe u

/-- Exponent modulo `d` at a prime, with value zero when the selector is not prime. -/
def selectedLabel (d p n : ℕ) : Multiplicative (ZMod d) :=
  if Nat.Prime p then Multiplicative.ofAdd (padicValNat p n : ZMod d) else 1

theorem selectedLabel_one (d p : ℕ) : selectedLabel d p 1 = 1 := by
  by_cases h : Nat.Prime p
  · simp [selectedLabel, h]
  · simp [selectedLabel, h]

theorem selectedLabel_mul (d p x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    selectedLabel d p (x*y) = selectedLabel d p x * selectedLabel d p y := by
  by_cases h : Nat.Prime p
  · let : Fact (Nat.Prime p) := ⟨h⟩
    apply Multiplicative.toAdd.injective
    simp only [selectedLabel, if_pos h]
    change (padicValNat p (x*y) : ZMod d) =
      (padicValNat p x : ZMod d) + (padicValNat p y : ZMod d)
    rw [padicValNat.mul hx.ne' hy.ne', Nat.cast_add]
  · simp [selectedLabel, h]

/-- A coloring may inspect the full support, exact fixed-prime valuations,
    and bounded residue information about any support-selected primes. -/
def selectedPrimeColor {ι : Type u} (d : ℕ) [NeZero d] (k r : ℕ)
    (p : ι → ℕ) (q : ℕ) (sel : Finset ℕ → Fin k → ℕ)
    (F : Finset ℕ → ℕ → (ι → ℕ) → (Fin k → Fin d) → Fin r) (n : ℕ) : Fin r :=
  F n.primeFactors (n % q) (fun i => padicValNat (p i) n)
    (fun j =>
      let z := Multiplicative.toAdd (selectedLabel d (sel n.primeFactors j) n)
      ⟨z.val, ZMod.val_lt z⟩)

theorem selected_prime_residues {ι : Type u} [Fintype ι]
    (d : ℕ) [NeZero d] (k r m q : ℕ) (hq : 0 < q)
    (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (sel : Finset ℕ → Fin k → ℕ)
    (F : Finset ℕ → ℕ → (ι → ℕ) → (Fin k → Fin d) → Fin r) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x ∧ q ∣ x) ∧ ∃ c : Fin r,
      ∀ T : Finset A, T.Nonempty →
        selectedPrimeColor d k r p q sel F (∑ x ∈ T, (x : ℕ)) = c ∧
        selectedPrimeColor d k r p q sel F (∏ x ∈ T, (x : ℕ)) = c := by
  classical
  let M : Finset ℕ → Type := fun _ => Fin k → Multiplicative (ZMod d)
  let psi : ∀ S, ℕ → M S := fun S n j => selectedLabel d (sel S j) n
  let G : ∀ S, ℕ → (ι → ℕ) → M S → Fin r := fun S t v z =>
    F S t v (fun j => ⟨(Multiplicative.toAdd (z j)).val,
      ZMod.val_lt (Multiplicative.toAdd (z j))⟩)
  have hcard : ∀ S, Fintype.card (M S) ≤ d^k := by
    intro S
    simp [M]
  have hone : ∀ S, psi S 1 = 1 := by
    intro S
    funext j
    exact selectedLabel_one d (sel S j)
  have hmul : ∀ S x y, 0 < x → 0 < y → psi S (x*y) = psi S x * psi S y := by
    intro S x y hx hy
    funext j
    exact selectedLabel_mul d (sel S j) x y hx hy
  obtain ⟨A, hA, hpos, c, hc⟩ :=
    AdaptiveColors172.support_dependent_finite_primes (d^k) r m q hq
      p hp M hcard psi hone hmul G
  refine ⟨A, hA, hpos, c, ?_⟩
  intro T hT
  have h := hc T hT
  simpa [AdaptiveColors172.supportDependentColor, selectedPrimeColor, psi, G] using h


/-- Color by the largest prime factor and its exponent modulo `d`.
For 0 and 1 the prime selector is not prime, so the exponent defaults to 0. -/
def largestPrimeResidueColor (d : ℕ) [NeZero d] (r : ℕ)
    (g : ℕ → Fin d → Fin r) (n : ℕ) : Fin r :=
  let p := n.primeFactors.sup id
  let z := Multiplicative.toAdd (selectedLabel d p n)
  g p ⟨z.val, ZMod.val_lt z⟩

theorem largest_prime_residue (d : ℕ) [NeZero d] (r m : ℕ)
    (g : ℕ → Fin d → Fin r) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ c : Fin r,
      ∀ T : Finset A, T.Nonempty →
        largestPrimeResidueColor d r g (∑ x ∈ T, (x : ℕ)) = c ∧
        largestPrimeResidueColor d r g (∏ x ∈ T, (x : ℕ)) = c := by
  classical
  let p : Empty → ℕ := Empty.elim
  have hp : ∀ i, Nat.Prime (p i) := fun i => Empty.elim i
  let sel : Finset ℕ → Fin 1 → ℕ := fun S _ => S.sup id
  let F : Finset ℕ → ℕ → (Empty → ℕ) → (Fin 1 → Fin d) → Fin r :=
    fun S _ _ v => g (S.sup id) (v ⟨0, by decide⟩)
  obtain ⟨A, hA, hpos, c, hc⟩ :=
    selected_prime_residues d 1 r m 1 (by omega) p hp sel F
  refine ⟨A, hA, (fun x hx => (hpos x hx).1), c, ?_⟩
  intro T hT
  have h := hc T hT
  simpa [selectedPrimeColor, largestPrimeResidueColor, sel, F] using h

#print axioms selected_prime_residues
#print axioms largest_prime_residue
end SelectedPrime172
