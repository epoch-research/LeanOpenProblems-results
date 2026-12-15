import Submission.TailResidues138

/-!
# Extending exact subset-sum windows of primes

A contiguous prime subset-sum window whose width is at least twice the largest
allowed prime extends to an entire tail without introducing any offset. This is
an arithmetic auxiliary lemma; it does not settle Erdős Problem 138.
-/

open Finset
open scoped BigOperators

namespace ExactTail138

/-- An exact subset sum of distinct primes in the indicated range. -/
def BoundedPrimeSum (lo cap n : ℕ) : Prop :=
  ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ lo ≤ p ∧ p ≤ cap) ∧ n = ∑ p ∈ P, p

lemma boundedPrimeSum_mono {lo p q n : ℕ} (hpq : p ≤ q)
    (h : BoundedPrimeSum lo p n) : BoundedPrimeSum lo q n := by
  obtain ⟨P, hP, hn⟩ := h
  refine ⟨P, ?_, hn⟩
  intro r hr
  obtain ⟨hprime, hlo, hcap⟩ := hP r hr
  exact ⟨hprime, hlo, hcap.trans hpq⟩

/-- Bertrand's postulate lets an exact prime subset-sum window grow forever. -/
theorem prime_sum_window_extend (lo a b cap : ℕ)
    (hcap : cap ≠ 0) (hlo : lo ≤ cap) (hab : a ≤ b)
    (hlen : a + 2 * cap ≤ b + 1)
    (hwindow : ∀ n, a ≤ n → n ≤ b → BoundedPrimeSum lo cap n) :
    ∀ n, a ≤ n → ∃ newCap, BoundedPrimeSum lo newCap n := by
  have extend : ∀ t : ℕ, ∀ n b cap : ℕ, n - b = t → a ≤ b → cap ≠ 0 →
      lo ≤ cap → a + 2 * cap ≤ b + 1 →
      (∀ m, a ≤ m → m ≤ b → BoundedPrimeSum lo cap m) → a ≤ n →
      ∃ newCap, BoundedPrimeSum lo newCap n := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro n b cap hdiff hab hcap hlo hlen hwindow han
      by_cases hnb : n ≤ b
      · exact ⟨cap, hwindow n han hnb⟩
      · obtain ⟨q, hq, hcapq, hqbound⟩ := Nat.exists_prime_lt_and_le_two_mul cap hcap
        have hloq : lo ≤ q := hlo.trans (Nat.le_of_lt hcapq)
        have hnewwindow : ∀ m, a ≤ m → m ≤ b + q → BoundedPrimeSum lo q m := by
          intro m ham hmb
          by_cases hmbold : m ≤ b
          · exact boundedPrimeSum_mono (Nat.le_of_lt hcapq) (hwindow m ham hmbold)
          · have hamq : a ≤ m - q := by omega
            have hmqb : m - q ≤ b := by omega
            obtain ⟨P, hP, hm⟩ := hwindow (m - q) hamq hmqb
            have hnot : q ∉ P := by
              intro hmem
              have hh := (hP q hmem).2.2
              omega
            refine ⟨insert q P, ?_, ?_⟩
            · intro p hp
              rcases Finset.mem_insert.mp hp with hpq | hp
              · subst p
                exact ⟨hq, hloq, le_rfl⟩
              · obtain ⟨hpprime, hlo', hpbound⟩ := hP p hp
                exact ⟨hpprime, hlo', hpbound.trans (Nat.le_of_lt hcapq)⟩
            · rw [Finset.sum_insert hnot]
              omega
        have hlt : n - (b + q) < t := by omega
        apply ih (n - (b + q)) hlt n (b + q) q rfl
        · omega
        · exact hq.ne_zero
        · exact hloq
        · omega
        · exact hnewwindow
        · exact han
  intro n hn
  exact extend (n - b) n b cap rfl hab hcap hlo hlen hwindow hn

/-- A wide finite prime subset-sum window covers every sufficiently large integer. -/
theorem prime_tail_from_window (lo cap a b : ℕ) (A : Finset ℕ)
    (hcap : cap ≠ 0) (hlo : lo ≤ cap) (hab : a ≤ b)
    (hlen : a + 2 * cap ≤ b + 1)
    (hA : ∀ p ∈ A, p.Prime ∧ lo ≤ p ∧ p ≤ cap)
    (hcover : TailResidues.Covers A a b) :
    ∀ n, a ≤ n → ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ lo ≤ p) ∧ n = ∑ p ∈ P, p := by
  have hwindow : ∀ n, a ≤ n → n ≤ b → BoundedPrimeSum lo cap n := by
    intro n hna hnb
    obtain ⟨T, hTA, hT⟩ := hcover n hna hnb
    refine ⟨T, fun p hp => hA p (hTA hp), ?_⟩
    simpa only [id_eq] using hT.symm
  intro n hn
  obtain ⟨newcap, P, hP, heq⟩ := prime_sum_window_extend lo a b cap
    hcap hlo hab hlen hwindow n hn
  exact ⟨P, fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩, heq⟩

#print axioms prime_sum_window_extend
#print axioms prime_tail_from_window
end ExactTail138
