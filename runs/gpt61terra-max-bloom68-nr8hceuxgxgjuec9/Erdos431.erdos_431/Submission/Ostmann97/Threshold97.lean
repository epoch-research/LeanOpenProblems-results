import Submission.Ostmann97.Bridge97

/-!
# A checked fixed-threshold obstruction

There are no infinite `A,B ⊆ ℕ` whose sumset agrees with the primes at
*every* `n ≥ 97`. This is a fixed numerical threshold: it does **not** prove
or disprove the original eventual-equality conjecture with an arbitrary,
unknown threshold. The finite obstruction covers 97 listed genuine primes
up to 1499 and uses primality of selected cross-sums up to 2997. The original
structural lemmas use CRT and Dirichlet to rule out sums divisible by 3.
-/

open scoped Pointwise
open Filter

namespace Ostmann97

set_option maxRecDepth 65536
set_option maxHeartbeats 0

lemma agreement_gives_eventual (A B : Set ℕ)
    (h : ∀ n ≥ 97, n ∈ (A+B : Set ℕ) ↔ n.Prime) :
    (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := by
  rw [Nat.cofinite_eq_atTop]
  apply Filter.eventually_atTop.mpr
  refine ⟨97, ?_⟩
  intro n hn
  exact propext (h n hn)

/-- Any two unbounded factors whose large cross-sums are prime each omit a
residue modulo 97. This uses only one large point from the opposite factor;
it does not need 97 itself to be represented. -/
theorem one_hole_97 (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hprime : ∀ a ∈ A, ∀ b ∈ B, 97 ≤ a+b → (a+b).Prime) :
    ∃ r s, r < 97 ∧ s < 97 ∧
      (∀ a ∈ A, a%97 ≠ r) ∧ (∀ b ∈ B, b%97 ≠ s) := by
  obtain ⟨a₀, ha₀, ha₀gt⟩ := hA.exists_gt 97
  obtain ⟨b₀, hb₀, hb₀gt⟩ := hB.exists_gt 97
  refine ⟨(97-b₀%97)%97, (97-a₀%97)%97,
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_, ?_⟩
  · intro a ha heq
    have hz : (a+b₀)%97 = 0 := by omega
    have hd : 97 ∣ a+b₀ := Nat.dvd_of_mod_eq_zero hz
    have hp := hprime a ha b₀ hb₀ (by omega)
    rcases hp.eq_one_or_self_of_dvd 97 hd with h | h <;> omega
  · intro b hb heq
    have hz : (a₀+b)%97 = 0 := by omega
    have hd : 97 ∣ a₀+b := Nat.dvd_of_mod_eq_zero hz
    have hp := hprime a₀ ha₀ b hb (by omega)
    rcases hp.eq_one_or_self_of_dvd 97 hd with h | h <;> omega

/-- The normalized case: zero in the even factor, with the other factor odd. -/
theorem normalized_no_agreement_97 (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite)
    (h97 : ∀ n ≥ 97, n ∈ (A+B : Set ℕ) ↔ n.Prime)
    (ha0 : 0 ∈ A)
    (ha_even : ∀ a ∈ A, a%2=0) (hb_odd : ∀ b ∈ B, b%2=1) : False := by
  have hco := agreement_gives_eventual A B h97
  have hprime : ∀ a ∈ A, ∀ b ∈ B, 97 ≤ a+b → (a+b).Prime := by
    intro a ha b hb hlarge
    exact (h97 (a+b) hlarge).mp (Set.add_mem_add ha hb)
  have hmod3 := Erdos431CRT.no_sum_divisible_by_three A B hA hB hco
  obtain ⟨r, s, hr, hs, ha_hole, hb_hole⟩ := one_hole_97 A B hA hB hprime
  apply no_genuine_grid A B r s hr hs ha0
    (fun a ha _ => ha_even a ha) (fun b hb _ => hb_odd b hb)
    (fun a ha _ => ha_hole a ha) (fun b hb _ => hb_hole b hb)
    (fun a ha b hb _ _ => hmod3 a ha b hb)
    (fun a ha b hb _ _ hlarge => hprime a ha b hb hlarge)
  intro p hp
  obtain ⟨hp97, _, hpprime⟩ := target_spec p hp
  exact (h97 p hp97).mpr hpprime

/-- Normalize the minimum of an even factor to zero without changing the
sumset or either infinitude hypothesis. -/
theorem even_first_no_agreement_97 (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite)
    (h97 : ∀ n ≥ 97, n ∈ (A+B : Set ℕ) ↔ n.Prime)
    (ha_even : ∀ a ∈ A, a%2=0) (hb_odd : ∀ b ∈ B, b%2=1) : False := by
  classical
  let a₀ := Nat.find hA.nonempty
  have ha₀ : a₀ ∈ A := Nat.find_spec hA.nonempty
  have hmin : ∀ a ∈ A, a₀ ≤ a := by
    intro a ha
    exact Nat.find_min' hA.nonempty ha
  let C := Erdos431CRT.transferLeft A a₀
  let D := Erdos431CRT.transferRight B a₀
  have hC : C.Infinite := Erdos431CRT.transfer_left_infinite A a₀ hA hmin
  have hD : D.Infinite := Erdos431CRT.transfer_right_infinite B a₀ hB
  have hCD : (C+D : Set ℕ) = A+B := Erdos431CRT.transfer_sum A B a₀ hmin
  have hc0 : 0 ∈ C := by
    refine ⟨a₀, ha₀, ?_⟩
    simp
  have heven0 := ha_even a₀ ha₀
  have hc_even : ∀ c ∈ C, c%2=0 := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := hc
    change (a-a₀)%2=0
    have haeven := ha_even a ha
    have hle := hmin a ha
    omega
  have hd_odd : ∀ d ∈ D, d%2=1 := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := hd
    change (b+a₀)%2=1
    have hbodd := hb_odd b hb
    omega
  have hCD97 : ∀ n ≥ 97, n ∈ (C+D : Set ℕ) ↔ n.Prime := by
    intro n hn
    rw [hCD]
    exact h97 n hn
  exact normalized_no_agreement_97 C D hC hD hCD97 hc0 hc_even hd_odd

/-- **Fixed-threshold partial result.** Two infinite sets of natural numbers
cannot have sumset exactly equal to the primes on the entire interval
`[97, ∞)`. This does not rule out agreement from a later threshold. -/
theorem no_agreement_from_ninety_seven (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite) :
    ¬ (∀ n ≥ 97, n ∈ (A+B : Set ℕ) ↔ n.Prime) := by
  intro h97
  have hco := agreement_gives_eventual A B h97
  rcases Erdos431CRT.summands_opposite_parity A B hA hB hco with h | h
  · exact even_first_no_agreement_97 A B hA hB h97 h.1 h.2
  · have hswap : ∀ n ≥ 97, n ∈ (B+A : Set ℕ) ↔ n.Prime := by
      intro n hn
      simpa [add_comm] using h97 n hn
    exact even_first_no_agreement_97 B A hB hA hswap h.2 h.1

/-- A witness form of the same result. -/
theorem mismatch_ge_ninety_seven (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite) :
    ∃ n ≥ 97, ¬ (n ∈ (A+B : Set ℕ) ↔ n.Prime) := by
  classical
  by_contra! h
  exact no_agreement_from_ninety_seven A B hA hB h

/-- Every fixed threshold at most 97 is also excluded. -/
theorem no_agreement_from_le_ninety_seven (A B : Set ℕ)
    (hA : A.Infinite) (hB : B.Infinite) (N : ℕ) (hN : N ≤ 97) :
    ¬ (∀ n ≥ N, n ∈ (A+B : Set ℕ) ↔ n.Prime) := by
  intro hagree
  apply no_agreement_from_ninety_seven A B hA hB
  intro n hn
  exact hagree n (by omega)

#print axioms finiteCNF_unsat
#print axioms no_genuine_grid
#print axioms no_agreement_from_ninety_seven
#print axioms mismatch_ge_ninety_seven
#print axioms no_agreement_from_le_ninety_seven
end Ostmann97
