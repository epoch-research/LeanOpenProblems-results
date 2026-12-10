import Submission.TorusBits

/-! # Sparse table bounds for words whose keys occur at most twice

A table on the seen keys realizing `MonoFlip` is determined by its bit at one position:
this bit selects which of the two prescribed sign patterns it realizes. We count such
tables directly in the powerset sum defining `bitProb`.
-/

namespace Torus138

open Finset

noncomputable section

variable {I : Type*} {k : ℕ}

/-- A weight bound on each realizing table only has to be paid twice. -/
private theorem sparseAux_two_tables (w : Fin k → I) (P : Fin k → Prop) (hk : 0 < k)
    {p c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ r ⊆ wordKeys w, MonoFlip w P r → bitWeight p (wordKeys w) r ≤ c) :
    bitProb p (wordKeys w) (MonoFlip w P) ≤ 2 * c := by
  classical
  let E := (wordKeys w).powerset.filter (MonoFlip w P)
  have info {r : Finset I} (hr : r ∈ E) : r ⊆ wordKeys w ∧ MonoFlip w P r :=
    ⟨mem_powerset.mp (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  let a : Fin k := ⟨0, hk⟩
  have pattern (t : Fin k) (r : Finset I) (hr : MonoFlip w P r) :
      w t ∈ r ↔ ((P t ↔ P a) ↔ w a ∈ r) := by
    rcases hr with h | h <;> rw [h t, h a] <;> by_cases ha : P a <;> simp [ha]
  have hcard : E.card ≤ 2 := calc
    E.card ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn (fun r : Finset I => decide (w a ∈ r)) (fun _ _ => mem_univ _)
      intro r hr s hs heq
      have ha : w a ∈ r ↔ w a ∈ s := decide_eq_decide.mp heq
      obtain ⟨hrw, hrP⟩ := info hr
      obtain ⟨hsw, hsP⟩ := info hs
      ext x
      by_cases hx : x ∈ wordKeys w
      · obtain ⟨t, rfl⟩ := mem_wordKeys.mp hx
        rw [pattern t r hrP, pattern t s hsP, ha]
      · exact iff_of_false (fun h => hx (hrw h)) (fun h => hx (hsw h))
    _ = 2 := by simp
  calc
    bitProb p (wordKeys w) (MonoFlip w P) = ∑ r ∈ E, bitWeight p (wordKeys w) r := by
      simp only [E, sum_filter, bitProb]
    _ ≤ ∑ _r ∈ E, c := sum_le_sum fun r hr => hw r (info hr).1 (info hr).2
    _ = (E.card : ℝ) * c := by simp
    _ ≤ 2 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc

/-- Summing the fiber bound over `r` counts all visits whose key belongs to `r`. -/
private theorem sparseAux_visits_mem_le (w : Fin k → I)
    (hrep : ∀ i, visits (fun t => w t = i) ≤ 2) (r : Finset I) :
    visits (fun t => w t ∈ r) ≤ 2 * r.card := by
  classical
  calc
    visits (fun t => w t ∈ r) = ∑ i ∈ r, visits (fun t => w t = i) := by
      symm
      unfold visits
      convert! sum_card_fiberwise_eq_card_filter univ r w using 1
      congr
    _ ≤ ∑ _i ∈ r, 2 := sum_le_sum fun i _ => hrep i
    _ = 2 * r.card := by simp [Nat.mul_comm]

/-- General sparse bound: every seen key costs a factor of at most `1-p`. -/
theorem sparseAux_monoFlip_le (w : Fin k → I) (P : Fin k → Prop) (hk : 0 < k)
    {p : ℝ} (hp : 0 ≤ p) (hpHalf : p ≤ 1/2)
    (hrep : ∀ i, visits (fun t => w t = i) ≤ 2) :
    bitProb p (wordKeys w) (MonoFlip w P) ≤ 2 * (1-p) ^ (k/2) := by
  have hq : 0 ≤ 1-p := by linarith
  have hkeys : k ≤ 2 * (wordKeys w).card := by
    simpa [visits] using sparseAux_visits_mem_le w hrep (wordKeys w)
  apply sparseAux_two_tables w P hk (pow_nonneg hq _)
  intro r hr _
  have hcard := card_le_card hr
  calc
    bitWeight p (wordKeys w) r ≤ (1-p) ^ r.card * (1-p) ^ ((wordKeys w).card - r.card) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (by linarith) _) (pow_nonneg hq _)
    _ = (1-p) ^ (wordKeys w).card := by rw [← pow_add, Nat.add_sub_of_le hcard]
    _ ≤ (1-p) ^ (k/2) := pow_le_pow_of_le_one hq (by linarith) (by omega)

/-- Balanced sparse bound: either sign pattern requires at least `k/8` distinct marked keys. -/
theorem sparseAux_monoFlip_le_of_balanced (w : Fin k → I) (P : Fin k → Prop) (hk : 0 < k)
    {p : ℝ} (hp : 0 ≤ p) (hpHalf : p ≤ 1/2)
    (hrep : ∀ i, visits (fun t => w t = i) ≤ 2) (hbal : Balanced P) :
    bitProb p (wordKeys w) (MonoFlip w P) ≤ 2 * p ^ (k/8) := by
  have hp1 : p ≤ 1 := by linarith
  apply sparseAux_two_tables w P hk (pow_nonneg hp _)
  intro r _ hflip
  have hcount : k ≤ 4 * visits (fun t => w t ∈ r) := by
    rcases hflip with h | h
    · simpa only [h] using hbal.1
    · simpa only [h] using hbal.2
  have hmarked : k / 8 ≤ r.card := by
    have := sparseAux_visits_mem_le w hrep r
    omega
  calc
    bitWeight p (wordKeys w) r ≤ p ^ r.card * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)) (pow_nonneg hp _)
    _ = p ^ r.card := mul_one _
    _ ≤ p ^ (k/8) := pow_le_pow_of_le_one hp hp1 hmarked

end

end Torus138
