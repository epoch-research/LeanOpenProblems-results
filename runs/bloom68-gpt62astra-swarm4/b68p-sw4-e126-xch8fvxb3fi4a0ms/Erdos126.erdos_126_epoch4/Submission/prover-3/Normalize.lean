import Submission.MainBound

/-! # The cardinality bound without a primitivity assumption

Erase zero and divide out the common divisor. The new off-diagonal sums divide
the old ones and hence have all their prime divisors in the original support.
-/
namespace Erdos126

theorem card_bound (A : Finset ℕ) :
    A.card ≤ 1 + 100 * ((∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card + 1)^4 := by
  classical
  let P := ∏ i ∈ A.offDiag, (i.1+i.2)
  let S := P.primeFactors
  change A.card ≤ 1 + 100 * (S.card + 1)^4
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨a,b⟩ hab
    obtain ⟨_, _, hne : a ≠ b⟩ := Finset.mem_offDiag.mp hab
    change a + b ≠ 0
    omega
  have hS (p) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors hp
  let B := A.erase 0
  have hprev : A.card ≤ B.card + 1 := by
    by_cases h : 0 ∈ A
    · exact (Finset.card_erase_add_one h).ge
    · simp [B, Finset.erase_eq_of_notMem h]
  rcases B.eq_empty_or_nonempty with hB | hB
  · rw [hB, Finset.card_empty] at hprev; omega
  have hpos (b) (hb : b ∈ B) : 0 < b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
  obtain ⟨v, hv₀, hv⟩ := Finset.extract_gcd (id : ℕ → ℕ) hB
  let g := B.gcd id
  have he (b) (hb : b ∈ B) : b = g * v b := hv₀ b hb
  have hvB (b) (hb : b ∈ B) : 0 < v b := by
    have hz (h : v b = 0) : b = 0 := by simpa [h] using he b hb
    exact Nat.pos_of_ne_zero ((hpos b hb).ne'.imp hz)
  have hCcard : (B.image v).card = B.card := by
    apply Finset.card_image_of_injOn
    intro b hb c hc heq
    calc
      b = g * v b := he _ hb
      _ = g * v c := by rw [heq]
      _ = c := (he _ hc).symm
  have hCpos (b) (hb : b ∈ B.image v) : 0 < b := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact hvB _ hc
  have hCs (b) (hb : b ∈ B.image v) (c) (hc : c ∈ B.image v) (hbc : b ≠ c) :
      (b+c).primeFactors ⊆ S := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    have huv : u ≠ w := fun h => hbc (congrArg _ h)
    have hpair : (u,w) ∈ A.offDiag :=
      Finset.mem_offDiag.mpr ⟨(Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hw).2, huv⟩
    have hdiv : v u + v w ∣ u + w := by
      use g
      calc
        u + w = g * v u + g * v w := congrArg₂ (·+·) (he _ hu) (he _ hw)
        _ = (v u + v w) * g := by ring
    exact Nat.primeFactors_mono (hdiv.trans (Finset.dvd_prod_of_mem (fun i => i.1+i.2) hpair)) hP
  have hCprim (p) (hp : p ∈ S) : ∃ a ∈ B.image v, ¬ p ∣ a := by
    by_contra! h
    have hd := Finset.dvd_gcd (s := B) (f := v) fun b hb => h _ (Finset.mem_image_of_mem _ hb)
    exact (hS p hp).not_dvd_one (hv ▸ hd)
  have hbound := primitive_bound hCpos hS hCs hCprim
  rw [hCcard] at hbound
  omega

end Erdos126
