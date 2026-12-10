import FormalConjecturesUtil

/-! # Prime support and normalization

Remove the optional entry zero, and divide all remaining elements by their common gcd.
The cardinal falls by at most one, pair sums still use the original allowed primes,
and no prime divides every element of the new set.
-/

namespace Erdos126

def sumPrimes (A : Finset ℕ) : Finset ℕ :=
  (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors

theorem prime_of_mem_sumPrimes {A : Finset ℕ} {p : ℕ} (h : p ∈ sumPrimes A) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactors h

theorem subset_sumPrimes {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    (a + b).primeFactors ⊆ sumPrimes A := by
  let F : ℕ × ℕ → ℕ := fun z => z.1 + z.2
  change (a+b).primeFactors ⊆ (∏ z ∈ A.offDiag, F z).primeFactors
  have hab : (a,b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩
  apply Nat.primeFactors_mono (Finset.dvd_prod_of_mem F hab)
  apply ne_of_gt
  apply Finset.prod_pos
  rintro ⟨x,y⟩ h
  have hne' : x ≠ y := (Finset.mem_offDiag.mp h).2.2
  change 0 < x+y
  omega

theorem normalized_exists (A : Finset ℕ) (hA : 3 ≤ A.card) :
    ∃ B : Finset ℕ, A.card ≤ B.card + 1 ∧ (∀ b ∈ B, 0 < b) ∧
    (∀ p ∈ sumPrimes A, ∃ b ∈ B, ¬ p ∣ b) ∧
    (∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b + c).primeFactors ⊆ sumPrimes A) := by
  let T := A.erase 0
  have hT : A.card ≤ T.card + 1 := by
    have h := Finset.pred_card_le_card_erase (s := A) (a := 0)
    dsimp [T]
    omega
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g, hg, hgg⟩ := Finset.extract_gcd (s := T) id hTne
  have hf (b) (hb : b ∈ T) : T.gcd id * g b = b := (hg b hb).symm
  have hpos {b : ℕ} (hb : b ∈ T) : 0 < b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
  have hinj : Set.InjOn g ↑T := by
    intro x hx y hy hxy
    rw [← hf x hx, ← hf y hy, hxy]
  refine ⟨T.image g, ?_, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn hinj]
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    by_contra! h
    have hz : g x = 0 := by omega
    have hz' := hf x hx
    rw [hz, mul_zero] at hz'
    exact (hpos hx).ne hz'
  · intro p hp
    by_contra! hall
    have hd : p ∣ T.gcd g := Finset.dvd_gcd (fun b hb => hall (g b) (Finset.mem_image_of_mem g hb))
    rw [hgg] at hd
    exact (prime_of_mem_sumPrimes hp).not_dvd_one hd
  · intro b hb c hc hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
    have hx' : x ∈ A := (Finset.mem_erase.mp hx).2
    have hy' : y ∈ A := (Finset.mem_erase.mp hy).2
    have hxy : x ≠ y := fun h => hne (congrArg g h)
    have hdiv : g x + g y ∣ x + y := by
      exact ⟨T.gcd id, by rw [mul_comm, mul_add, hf x hx, hf y hy]⟩
    exact (Nat.primeFactors_mono hdiv (by have := hpos hx; omega)).trans (subset_sumPrimes hx' hy' hxy)

end Erdos126
