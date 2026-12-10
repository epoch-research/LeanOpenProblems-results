import FormalConjecturesUtil

/-! Prime support of the pair-sum product and attained-minimum characterizations. -/

namespace Erdos126Investigation

open Finset

def pairProd (A : Finset ℕ) : ℕ := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)

def countPrimes (A : Finset ℕ) : ℕ := (pairProd A).primeFactors.card

def IsMaximal (f : ℕ → ℕ) : Prop := ∀ n,
  IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ countPrimes A} (f n)

lemma offDiag_sum_ne_zero {A : Finset ℕ} {ab : ℕ × ℕ}
    (h : ab ∈ A.offDiag) : ab.1 + ab.2 ≠ 0 := by
  have hne := (Finset.mem_offDiag.mp h).2.2
  omega

lemma pairProd_ne_zero (A : Finset ℕ) : pairProd A ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun _ h ↦ offDiag_sum_ne_zero h)

lemma mem_primeSupport_iff (A : Finset ℕ) (p : ℕ) :
    p ∈ (pairProd A).primeFactors ↔
      ∃ ab ∈ A.offDiag, p ∈ (ab.1 + ab.2).primeFactors := by
  rw [Nat.mem_primeFactors_of_ne_zero (pairProd_ne_zero A)]
  constructor
  · rintro ⟨hp, hdvd⟩
    obtain ⟨ab, hab, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    exact ⟨ab, hab, Nat.mem_primeFactors.mpr ⟨hp, hdiv, offDiag_sum_ne_zero hab⟩⟩
  · rintro ⟨ab, hab, hpab⟩
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hpab
    refine ⟨hp, ?_⟩
    exact (hp.prime.dvd_finsetProd_iff _).mpr ⟨ab, hab, hdiv⟩

lemma primeSupport_eq (A : Finset ℕ) :
    (pairProd A).primeFactors = A.offDiag.biUnion (fun ab ↦ (ab.1 + ab.2).primeFactors) := by
  ext p
  simp only [Finset.mem_biUnion, mem_primeSupport_iff]

lemma maximal_iff_attained (f : ℕ → ℕ) :
    IsMaximal f ↔ ∀ n,
      (∀ A : Finset ℕ, A.card = n → f n ≤ countPrimes A) ∧
      ∃ A : Finset ℕ, A.card = n ∧ countPrimes A = f n := by
  classical
  constructor
  · intro hf n
    have hn := hf n
    refine ⟨hn.1, ?_⟩
    by_contra h
    have hs : f n + 1 ∈ {m | ∀ A : Finset ℕ, A.card = n → m ≤ countPrimes A} := by
      intro A hA
      have hle := hn.1 A hA
      have hne : countPrimes A ≠ f n := by
        intro heq
        exact h ⟨A, hA, heq⟩
      omega
    have := hn.2 hs
    omega
  · intro hf n
    obtain ⟨hl, A, hA, heq⟩ := hf n
    refine ⟨hl, ?_⟩
    intro m hm
    simpa [heq] using hm A hA

lemma exists_minimizer (n : ℕ) :
    ∃ m : ℕ, (∃ A : Finset ℕ, A.card = n ∧ countPrimes A = m) ∧
      ∀ A : Finset ℕ, A.card = n → m ≤ countPrimes A := by
  classical
  have hex : ∃ m, ∃ A : Finset ℕ, A.card = n ∧ countPrimes A = m :=
    ⟨countPrimes (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩
  exact ⟨Nat.find hex, Nat.find_spec hex,
    fun A hA ↦ Nat.find_min' hex ⟨A, hA, rfl⟩⟩

lemma exists_maximal : ∃ f : ℕ → ℕ, IsMaximal f := by
  classical
  choose f hfmin hflower using exists_minimizer
  exact ⟨f, (maximal_iff_attained f).mpr (fun n ↦ ⟨hflower n, hfmin n⟩)⟩

lemma maximal_unique {f g : ℕ → ℕ} (hf : IsMaximal f) (hg : IsMaximal g) : f = g := by
  funext n
  exact (hf n).unique (hg n)

example : countPrimes {0, 1} = 0 := by
  norm_num [countPrimes, pairProd, Finset.offDiag_insert]
example : countPrimes {1, 5, 7, 11} = 2 := by
  norm_num [countPrimes, pairProd, Finset.offDiag_insert]
  rw [show (3962711310336 : ℕ) = 2 ^ 26 * 3 ^ 10 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 2),
    Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 3)]
  decide


end Erdos126Investigation
