import FormalConjecturesUtil

/-! # Reduction to a positive primitive set -/
namespace Erdos126

/-- The primes occurring among pair sums (only unequal elements are used). -/
def sumPrimes (A : Finset ℕ) : Finset ℕ :=
  (∏ ⟨a,b⟩ ∈ A.offDiag, (a + b)).primeFactors

lemma prime_mem_sumPrimes {A : Finset ℕ} {p : ℕ} (hp : p ∈ sumPrimes A) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

lemma pairFactors_subset_sumPrimes {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hne : a ≠ b) : (a + b).primeFactors ⊆ sumPrimes A := by
  have hd : (a,b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩
  have hprod : (∏ i ∈ A.offDiag, (i.1 + i.2)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ⟨x,y⟩ hxy
    have h : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    dsimp
    omega
  exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun (i : ℕ × ℕ) ↦ i.1 + i.2) hd) hprod

/-- Discard zero, then divide out the common divisor without introducing any new prime. -/
lemma exists_primitive_for_sumPrimes (A : Finset ℕ) (hc : 2 ≤ A.card) :
    ∃ B : Finset ℕ, A.card ≤ B.card + 1 ∧ (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ sumPrimes A) := by
  classical
  let D := A.erase 0
  have hD : A.card - 1 ≤ D.card := Finset.pred_card_le_card_erase
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have hn (a) (ha : a ∈ D) : a ≠ 0 := (Finset.mem_erase.mp ha).1
  obtain ⟨g, hmult, hgcd⟩ := Finset.extract_gcd (id : ℕ → ℕ) ⟨x, hx⟩
  have hπ : Set.InjOn g ↑D := by
    intro a ha b hb he
    calc a = D.gcd id * g a := hmult a ha
         _ = D.gcd id * g b := by rw [he]
         _ = b := (hmult b hb).symm
  refine ⟨D.image g, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hπ]
    omega
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    apply Nat.pos_of_ne_zero
    intro h
    exact hn b hb (by simpa [h] using hmult b hb)
  · simpa [Finset.gcd_image] using hgcd
  · intro a ha b hb hab
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    have hzw : z ≠ w := fun he ↦ hab (congrArg g he)
    refine (Nat.primeFactors_mono ?_ (show z + w ≠ 0 by have := hn z hz; omega)).trans
      (pairFactors_subset_sumPrimes (Finset.mem_of_mem_erase hz) (Finset.mem_of_mem_erase hw) hzw)
    refine ⟨D.gcd id, ?_⟩
    calc
      z + w = D.gcd id * g z + D.gcd id * g w := congrArg₂ (· + ·) (hmult z hz) (hmult w hw)
      _ = _ := by ring

/-- Lift any cardinal bound for positive primitive sets to general sets. -/
lemma sumPrimes_card_reduction {F : ℕ → ℕ}
    (hF : ∀ B S : Finset ℕ, (∀ b ∈ B, 0 < b) → B.gcd id = 1 →
       (∀ p ∈ S, Nat.Prime p) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ S) →
       B.card ≤ F S.card) (A : Finset ℕ) : A.card ≤ F (sumPrimes A).card + 1 := by
  by_cases hc : 2 ≤ A.card
  · obtain ⟨B,hcard,hpos,hg,hs⟩ := exists_primitive_for_sumPrimes A hc
    exact hcard.trans (Nat.add_le_add_right (hF B _ hpos hg (fun _ hp ↦ prime_mem_sumPrimes hp) hs) 1)
  · omega
end Erdos126
