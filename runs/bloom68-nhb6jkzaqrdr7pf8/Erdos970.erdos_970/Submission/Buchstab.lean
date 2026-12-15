import FormalConjecturesUtil
import Submission.Basic

/-!
# Buchstab Identity, Odd Primorials, and Tree Bounds for Erdős Problem 970

This module proves:
1. Basic properties of the odd primorial `oddPrimorial z` and the bound `oddPrimorial z ≤ 4 ^ z`.
2. The Euler product `oddEulerProd z` and the exact telescoping identity
   `∑ p ∈ oddPrimesIn a b, oddEulerProd (p - 1) / p = oddEulerProd a - oddEulerProd b`.
3. The exact pointwise Buchstab identity on intervals of odd primes `(a, b]`.
4. The algebraic remainder telescoping identity and `Finset.card_le_card` node bounds.
-/

namespace Erdos970

open scoped BigOperators

/-- Odd primes in `(a, b]`. -/
def oddPrimesIn (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter (fun p => p.Prime ∧ p ≠ 2)

/-- Odd primes up to `z`, i.e., in `(2, z]`. -/
def oddPrimesUpTo (z : ℕ) : Finset ℕ :=
  oddPrimesIn 2 z

/-- Product of all odd primes `≤ z`. -/
def oddPrimorial (z : ℕ) : ℕ :=
  ∏ p ∈ oddPrimesUpTo z, p

lemma mem_oddPrimesIn {a b p : ℕ} :
    p ∈ oddPrimesIn a b ↔ a < p ∧ p ≤ b ∧ p.Prime ∧ p ≠ 2 := by
  simp only [oddPrimesIn, Finset.mem_filter, Finset.mem_Ioc]
  tauto

lemma mem_oddPrimesUpTo {z p : ℕ} :
    p ∈ oddPrimesUpTo z ↔ 2 < p ∧ p ≤ z ∧ p.Prime := by
  rw [oddPrimesUpTo, mem_oddPrimesIn]
  constructor
  · rintro ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3, by omega⟩

lemma oddPrimorial_pos (z : ℕ) : 0 < oddPrimorial z := by
  unfold oddPrimorial
  apply Finset.prod_pos
  intro p hp
  exact (mem_oddPrimesUpTo.mp hp).2.2.pos

lemma oddPrimorial_le_primorial (z : ℕ) : oddPrimorial z ≤ primorial z := by
  unfold oddPrimorial primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    rw [mem_oddPrimesUpTo] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.2.2⟩
  · intro p hp _
    rw [Finset.mem_filter] at hp
    exact hp.2.pos

lemma oddPrimorial_le_four_pow (z : ℕ) : oddPrimorial z ≤ 4 ^ z :=
  le_trans (oddPrimorial_le_primorial z) (primorial_le_four_pow z)

lemma dvd_oddPrimorial_iff {p z : ℕ} (hp : p.Prime) :
    p ∣ oddPrimorial z ↔ 2 < p ∧ p ≤ z := by
  unfold oddPrimorial
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rw [mem_oddPrimesUpTo] at hq
    have hq_eq : p = q := (Nat.dvd_prime hq.2.2).mp hpq |>.resolve_left hp.ne_one
    subst hq_eq
    exact ⟨hq.1, hq.2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p, mem_oddPrimesUpTo.mpr ⟨h1, h2, hp⟩, dvd_rfl⟩

lemma coprime_oddPrimorial_iff {w z : ℕ} :
    w.Coprime (oddPrimorial z) ↔ ∀ p ∈ oddPrimesUpTo z, ¬(p ∣ w) := by
  unfold oddPrimorial
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hp_dvd
    have hp_prime : p.Prime := (mem_oddPrimesUpTo.mp hp).2.2
    have hcop : w.Coprime p := h p hp
    have hdvd1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hp_dvd dvd_rfl
    exact hp_prime.not_dvd_one hdvd1
  · intro h p hp
    have hp_prime : p.Prime := (mem_oddPrimesUpTo.mp hp).2.2
    exact (hp_prime.coprime_iff_not_dvd.mpr (h p hp)).symm

/-- Euler product `V(z) = ∏_{2 < p ≤ z} (1 - 1 / p)`. -/
noncomputable def oddEulerProd (z : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesUpTo z, (1 - 1 / (p : ℝ))

lemma oddEulerProd_pos (z : ℕ) : 0 < oddEulerProd z := by
  unfold oddEulerProd
  apply Finset.prod_pos
  intro p hp
  have hp2 : 2 < p := (mem_oddPrimesUpTo.mp hp).1
  have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have : 1 / (p : ℝ) < 1 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

lemma oddEulerProd_le_one (z : ℕ) : oddEulerProd z ≤ 1 := by
  unfold oddEulerProd
  apply Finset.prod_le_one
  · intro p hp
    have hp2 : 2 < p := (mem_oddPrimesUpTo.mp hp).1
    have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_oddPrimesUpTo.mp hp).2.2.pos
    have : 0 ≤ 1 / (p : ℝ) := div_nonneg zero_le_one (le_of_lt hp_pos)
    linarith

lemma oddPrimesIn_succ (a b : ℕ) (hle : a ≤ b) :
    oddPrimesIn a (b + 1) =
      if (b + 1).Prime ∧ b + 1 ≠ 2 then insert (b + 1) (oddPrimesIn a b)
      else oddPrimesIn a b := by
  ext p
  simp only [mem_oddPrimesIn]
  split_ifs with h
  · simp only [Finset.mem_insert, mem_oddPrimesIn]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · left; rfl
      · right; exact ⟨h1, Nat.le_of_lt_succ hlt, h3, h4⟩
    · rintro (rfl | ⟨h1, h2, h3, h4⟩)
      · exact ⟨by omega, le_rfl, h.1, h.2⟩
      · exact ⟨h1, by omega, h3, h4⟩
  · simp only [mem_oddPrimesIn]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact False.elim (h ⟨h3, h4⟩)
      · exact ⟨h1, Nat.le_of_lt_succ hlt, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by omega, h3, h4⟩

lemma oddEulerProd_succ (b : ℕ) (hb : 2 ≤ b) :
    oddEulerProd (b + 1) =
      if (b + 1).Prime ∧ b + 1 ≠ 2 then oddEulerProd b * (1 - 1 / ((b + 1 : ℕ) : ℝ))
      else oddEulerProd b := by
  unfold oddEulerProd oddPrimesUpTo
  rw [oddPrimesIn_succ 2 b hb]
  split_ifs with h
  · have hnot_mem : b + 1 ∉ oddPrimesIn 2 b := by
      rw [mem_oddPrimesIn]
      omega
    rw [Finset.prod_insert hnot_mem, mul_comm]
  · rfl

/-- Exact 10-line Euler-product telescoping identity:
`∑_{a < p ≤ b, p odd prime} V(p - 1) / p = V(a) - V(b)`. -/
theorem sum_oddEulerProd_div_eq_sub {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    ∑ p ∈ oddPrimesIn a b, oddEulerProd (p - 1) / (p : ℝ) =
      oddEulerProd a - oddEulerProd b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hle with h_eq | hlt
    · subst h_eq
      simp [oddPrimesIn]
    · have hle' : a ≤ b := Nat.le_of_lt_succ hlt
      have hb2 : 2 ≤ b := le_trans ha hle'
      rw [oddPrimesIn_succ a b hle', oddEulerProd_succ b hb2]
      by_cases h : (b + 1).Prime ∧ b + 1 ≠ 2
      · rw [if_pos h, if_pos h]
        have hnot_mem : b + 1 ∉ oddPrimesIn a b := by
          rw [mem_oddPrimesIn]; omega
        rw [Finset.sum_insert hnot_mem, ih hle']
        simp only [Nat.add_sub_cancel]
        ring
      · rw [if_neg h, if_neg h]
        exact ih hle'

lemma oddPrimorial_succ (b : ℕ) (hb : 2 ≤ b) :
    oddPrimorial (b + 1) =
      if (b + 1).Prime ∧ b + 1 ≠ 2 then (b + 1) * oddPrimorial b
      else oddPrimorial b := by
  unfold oddPrimorial oddPrimesUpTo
  rw [oddPrimesIn_succ 2 b hb]
  split_ifs with h
  · have hnot_mem : b + 1 ∉ oddPrimesIn 2 b := by
      rw [mem_oddPrimesIn]; omega
    rw [Finset.prod_insert hnot_mem]
  · rfl

/-- Indicator `1_{gcd(w, P_odd(z)) = 1}`. -/
def oddCoprimeInd (w z : ℕ) : ℝ :=
  if w.Coprime (oddPrimorial z) then 1 else 0

lemma oddCoprimeInd_succ (w b : ℕ) (hb : 2 ≤ b) :
    oddCoprimeInd w (b + 1) =
      if (b + 1).Prime ∧ b + 1 ≠ 2 then
        oddCoprimeInd w b - (if b + 1 ∣ w then oddCoprimeInd (w / (b + 1)) b else 0)
      else oddCoprimeInd w b := by
  by_cases h : (b + 1).Prime ∧ b + 1 ≠ 2
  · rw [if_pos h]
    unfold oddCoprimeInd
    rw [oddPrimorial_succ b hb, if_pos h]
    set P := oddPrimorial b
    have hcop_P : (b + 1).Coprime P := by
      rw [coprime_oddPrimorial_iff]
      intro q hq hdvd
      have hq_2 : 2 < q := (mem_oddPrimesUpTo.mp hq).1
      have hq_le : q ≤ b := (mem_oddPrimesUpTo.mp hq).2.1
      rcases (Nat.dvd_prime h.1).mp hdvd with rfl | rfl <;> omega
    have hcop_b_iff : w.Coprime (b + 1) ↔ ¬(b + 1 ∣ w) := by
      rw [Nat.coprime_comm, h.1.coprime_iff_not_dvd]
    have hcop_mul_iff : w.Coprime ((b + 1) * P) ↔ ¬(b + 1 ∣ w) ∧ w.Coprime P := by
      rw [Nat.coprime_mul_iff_right, hcop_b_iff]
    by_cases hdvd : b + 1 ∣ w
    · have hnot_cop1 : ¬(w.Coprime ((b + 1) * P)) := by
        rw [hcop_mul_iff]; tauto
      rw [if_neg hnot_cop1, if_pos hdvd]
      obtain ⟨k, rfl⟩ := hdvd
      have hdiv : (b + 1) * k / (b + 1) = k := Nat.mul_div_right k (by omega)
      rw [hdiv]
      have hcop_k_iff : ((b + 1) * k).Coprime P ↔ k.Coprime P := by
        rw [Nat.coprime_mul_iff_left]
        exact ⟨fun h => h.2, fun h => ⟨hcop_P, h⟩⟩
      by_cases hkP : k.Coprime P
      · rw [if_pos (hcop_k_iff.mpr hkP), if_pos hkP]; ring
      · rw [if_neg (mt hcop_k_iff.mp hkP), if_neg hkP]; ring
    · rw [if_neg hdvd, sub_zero]
      by_cases hwP : w.Coprime P
      · have hcop1 : w.Coprime ((b + 1) * P) := hcop_mul_iff.mpr ⟨hdvd, hwP⟩
        rw [if_pos hcop1, if_pos hwP]
      · have hnot_cop1 : ¬(w.Coprime ((b + 1) * P)) := fun hc => hwP (hcop_mul_iff.mp hc).2
        rw [if_neg hnot_cop1, if_neg hwP]
  · rw [if_neg h]
    unfold oddCoprimeInd
    rw [oddPrimorial_succ b hb, if_neg h]

/-- Exact Pointwise Buchstab Identity on `(a, b]`:
`1_{gcd(w, P_odd(a)) = 1} - 1_{gcd(w, P_odd(b)) = 1} = ∑_{a < p ≤ b, p odd prime} 1_{p ∣ w} 1_{gcd(w/p, P_odd(p-1)) = 1}`. -/
theorem buchstab_telescoping (w : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    oddCoprimeInd w a - oddCoprimeInd w b =
      ∑ p ∈ oddPrimesIn a b, (if p ∣ w then oddCoprimeInd (w / p) (p - 1) else 0) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hle with h_eq | hlt
    · subst h_eq
      simp [oddPrimesIn]
    · have hle' : a ≤ b := Nat.le_of_lt_succ hlt
      have hb2 : 2 ≤ b := le_trans ha hle'
      rw [oddPrimesIn_succ a b hle', oddCoprimeInd_succ w b hb2]
      by_cases h : (b + 1).Prime ∧ b + 1 ≠ 2
      · rw [if_pos h, if_pos h]
        have hnot_mem : b + 1 ∉ oddPrimesIn a b := by
          rw [mem_oddPrimesIn]; omega
        rw [Finset.sum_insert hnot_mem, ← ih hle']
        simp only [Nat.add_sub_cancel]
        ring
      · rw [if_neg h, if_neg h]
        exact ih hle'

/-- 1-line algebraic remainder telescoping identity for `d = p₁ * m`:
`r_{p₁ m}(I) = r_{p₁}(J_m) + r_m(I) / p₁`. -/
lemma rem_mul_telescope (N_pm N_m p₁ m M : ℝ) (hp₁ : p₁ ≠ 0) :
    N_pm - M / (p₁ * m) = (N_pm - N_m / p₁) + (N_m - M / m) / p₁ := by
  field_simp
  ring

/-- 1-line `Finset.card_le_card` bound for any `S ⊆ Finset.Icc 1 B`. -/
lemma card_le_of_subset_Icc {S : Finset ℕ} {B : ℕ} (h : ∀ d ∈ S, 1 ≤ d ∧ d ≤ B) :
    S.card ≤ B := by
  have hsub : S ⊆ Finset.Icc 1 B := fun d hd => Finset.mem_Icc.mpr (h d hd)
  calc S.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
    _ = B := by simp

lemma oddCoprimeInd_nonneg (w z : ℕ) : 0 ≤ oddCoprimeInd w z := by
  unfold oddCoprimeInd
  split_ifs <;> norm_num

lemma oddCoprimeInd_le_one (w z : ℕ) : oddCoprimeInd w z ≤ 1 := by
  unfold oddCoprimeInd
  split_ifs <;> norm_num

/-- Monotonicity of the Euler product `V(z)`: `V(b) ≤ V(a)` for `2 ≤ a ≤ b`. -/
lemma oddEulerProd_antitone {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    oddEulerProd b ≤ oddEulerProd a := by
  have htel := sum_oddEulerProd_div_eq_sub ha hle
  have hnonneg : 0 ≤ ∑ p ∈ oddPrimesIn a b, oddEulerProd (p - 1) / (p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_oddPrimesIn.mp hp).2.2.1.pos
    exact div_nonneg (le_of_lt (oddEulerProd_pos (p - 1))) (le_of_lt hp_pos)
  linarith

/-- Pointwise monotonicity of the coprimality indicator:
`1_{gcd(w, P_odd(b)) = 1} ≤ 1_{gcd(w, P_odd(a)) = 1}` for `2 ≤ a ≤ b`. -/
lemma oddCoprimeInd_antitone (w : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    oddCoprimeInd w b ≤ oddCoprimeInd w a := by
  have htel := buchstab_telescoping w ha hle
  have hnonneg : 0 ≤ ∑ p ∈ oddPrimesIn a b, (if p ∣ w then oddCoprimeInd (w / p) (p - 1) else 0) := by
    apply Finset.sum_nonneg
    intro p _
    split_ifs
    · exact oddCoprimeInd_nonneg (w / p) (p - 1)
    · norm_num
  linarith

/-- Pointwise Buchstab upper bound on `oddCoprimeInd w a - oddCoprimeInd w b` when `p - 1`
is weakened to `z₁ p ≤ p - 1` (`2 ≤ z₁ p`). -/
theorem buchstab_upper_step (w : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p ∈ oddPrimesIn a b, 2 ≤ z₁ p)
    (hz₁_high : ∀ p ∈ oddPrimesIn a b, z₁ p ≤ p - 1) :
    oddCoprimeInd w a - oddCoprimeInd w b ≤
      ∑ p ∈ oddPrimesIn a b, (if p ∣ w then oddCoprimeInd (w / p) (z₁ p) else 0) := by
  rw [buchstab_telescoping w ha hle]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with hdvd
  · exact oddCoprimeInd_antitone (w / p) (hz₁_low p hp) (hz₁_high p hp)
  · rfl

/-- Exact Active-Node Pointwise Buchstab Identity for 1 step with cutoff `z₁ p`:
the difference between the weakened sum and `oddCoprimeInd w a - oddCoprimeInd w b`
equals the sum over dropped primes `z₁ p < q ≤ p - 1`. -/
theorem buchstab_active_diff (w : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p ∈ oddPrimesIn a b, 2 ≤ z₁ p)
    (hz₁_high : ∀ p ∈ oddPrimesIn a b, z₁ p ≤ p - 1) :
    (∑ p ∈ oddPrimesIn a b, (if p ∣ w then oddCoprimeInd (w / p) (z₁ p) else 0)) -
      (oddCoprimeInd w a - oddCoprimeInd w b) =
    ∑ p ∈ oddPrimesIn a b,
      (if p ∣ w then
        ∑ q ∈ oddPrimesIn (z₁ p) (p - 1),
          (if q ∣ (w / p) then oddCoprimeInd (w / p / q) (q - 1) else 0)
      else 0) := by
  rw [buchstab_telescoping w ha hle, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with hdvd
  · exact buchstab_telescoping (w / p) (hz₁_low p hp) (hz₁_high p hp)
  · ring

/-- Cubic tree step bound: if `d ≤ N`, `d * p₂ ^ 3 ≤ D`, and `p₃ ≤ p₂`,
then `(d * p₂ * p₃) ^ 3 ≤ N * D ^ 2`. -/
lemma tree_cubic_step_bound {d p₂ p₃ N D : ℕ}
    (hN : d ≤ N) (hD : d * p₂ ^ 3 ≤ D) (hp : p₃ ≤ p₂) :
    (d * p₂ * p₃) ^ 3 ≤ N * D ^ 2 := by
  have hp3 : p₃ ^ 3 ≤ p₂ ^ 3 := Nat.pow_le_pow_left hp 3
  calc (d * p₂ * p₃) ^ 3
      = d * (d * p₂ ^ 3) * (d * p₃ ^ 3) := by ring
    _ ≤ d * (d * p₂ ^ 3) * (d * p₂ ^ 3) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_left d hp3
    _ ≤ N * D * D := by
        apply Nat.mul_le_mul (Nat.mul_le_mul hN hD) hD
    _ = N * D ^ 2 := by ring

/-- Even node cubic bound: if `d ≤ N` and `d * p₂ ^ 3 ≤ D`, then `(d * p₂) ^ 3 ≤ N ^ 2 * D`. -/
lemma tree_even_cubic_bound {d p₂ N D : ℕ}
    (hN : d ≤ N) (hD : d * p₂ ^ 3 ≤ D) :
    (d * p₂) ^ 3 ≤ N ^ 2 * D := by
  calc (d * p₂) ^ 3
      = d * d * (d * p₂ ^ 3) := by ring
    _ ≤ N * N * D := Nat.mul_le_mul (Nat.mul_le_mul hN hN) hD
    _ = N ^ 2 * D := by ring

/-- Depth prime decay bound: if `z ^ m ≤ d` and `d * z ^ 3 ≤ D`, then `z ^ (m + 3) ≤ D`. -/
lemma depth_prime_decay_pow {z m d D : ℕ}
    (h1 : z ^ m ≤ d) (h2 : d * z ^ 3 ≤ D) :
    z ^ (m + 3) ≤ D := by
  calc z ^ (m + 3)
      = z ^ m * z ^ 3 := by ring
    _ ≤ d * z ^ 3 := Nat.mul_le_mul_right (z ^ 3) h1
    _ ≤ D := h2

/-- 1-line `Finset.card_le_card` tail bound: the number of nodes `d ∈ S` with `q ≤ z d`
when `d * (z d) ^ 3 ≤ D` is at most `D / q ^ 3`. -/
lemma card_tail_le_div_cube {S : Finset ℕ} {z : ℕ → ℕ} {D q : ℕ} (hq : 0 < q)
    (hpos : ∀ d ∈ S, 1 ≤ d) (hD : ∀ d ∈ S, d * (z d) ^ 3 ≤ D) :
    (S.filter (fun d => q ≤ z d)).card ≤ D / q ^ 3 := by
  apply card_le_of_subset_Icc
  intro d hd
  rw [Finset.mem_filter] at hd
  refine ⟨hpos d hd.1, ?_⟩
  have hq3_pos : 0 < q ^ 3 := Nat.pow_pos hq
  rw [Nat.le_div_iff_mul_le hq3_pos]
  calc d * q ^ 3
      ≤ d * (z d) ^ 3 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hd.2 3)
    _ ≤ D := hD d hd.1

/-
## Exact `m`-Fold Box Convolution Remainder Bound
-/

/-- Given `Odd d`, in any interval `[j₀, j₀ + L)` with `L ≤ d`, at most one index `a`
satisfies `(d : ℤ) ∣ x₀ + 2 * a`. -/
lemma card_filter_dvd_Ico_le_one {d j₀ L : ℕ} (hd : Odd d) (hL : L ≤ d) (x₀ : ℤ) :
    ((Finset.Ico j₀ (j₀ + L)).filter (fun a : ℕ => (d : ℤ) ∣ x₀ + 2 * (a : ℤ))).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a₁ a₂ ha₁ ha₂
  rw [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
  have hnot_lt : ∀ u v : ℕ, u < j₀ + L → v < j₀ + L → j₀ ≤ u → j₀ ≤ v →
      (d : ℤ) ∣ x₀ + 2 * (u : ℤ) → (d : ℤ) ∣ x₀ + 2 * (v : ℤ) → ¬(u < v) := by
    intro u v hu hv hju hjv hdu hdv hlt
    have hdiff : (d : ℤ) ∣ (x₀ + 2 * (v : ℤ)) - (x₀ + 2 * (u : ℤ)) := dvd_sub hdv hdu
    have hdiff_eq : (x₀ + 2 * (v : ℤ)) - (x₀ + 2 * (u : ℤ)) = ((2 * (v - u) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (le_of_lt hlt)]
      ring
    rw [hdiff_eq] at hdiff
    have hdvd_nat : d ∣ 2 * (v - u) := Int.natCast_dvd_natCast.mp hdiff
    have hcop2 : d.Coprime 2 := by
      rw [Nat.Coprime, Nat.gcd_comm]
      rcases hd with ⟨k, rfl⟩
      have : (2 * k + 1) % 2 = 1 := by omega
      rw [Nat.gcd_rec, this]
      simp
    have hdvd_sub : d ∣ v - u := hcop2.dvd_of_dvd_mul_left hdvd_nat
    have hle_d : d ≤ v - u := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd_sub
    omega
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact False.elim (hnot_lt a₁ a₂ ha₁.1.2 ha₂.1.2 ha₁.1.1 ha₂.1.1 ha₁.2 ha₂.2 hlt)
  · rfl
  · exact False.elim (hnot_lt a₂ a₁ ha₂.1.2 ha₁.1.2 ha₂.1.1 ha₁.1.1 ha₂.2 ha₁.2 hgt)

/-- Given `Odd d`, in any full period `[j₀, j₀ + d)` of length `d`, there is at least one
index `a` satisfying `(d : ℤ) ∣ x₀ + 2 * a` (explicitly constructed via `2⁻¹ ≡ d/2 + 1 (mod d)`). -/
lemma exists_dvd_Ico_period {d j₀ : ℕ} (hd : Odd d) (x₀ : ℤ) :
    ∃ a ∈ Finset.Ico j₀ (j₀ + d), (d : ℤ) ∣ x₀ + 2 * (a : ℤ) := by
  rcases hd with ⟨k, rfl⟩
  set D : ℤ := 2 * (k : ℤ) + 1
  have hD_pos : 0 < D := by omega
  set z : ℤ := -x₀ * ((k : ℤ) + 1) - (j₀ : ℤ)
  set c : ℤ := z % D
  have hc_nonneg : 0 ≤ c := Int.emod_nonneg z (ne_of_gt hD_pos)
  have hc_lt : c < D := Int.emod_lt_of_pos z hD_pos
  set c₀ : ℕ := c.toNat
  have hc₀_eq : (c₀ : ℤ) = c := Int.toNat_of_nonneg hc_nonneg
  have hc₀_lt : c₀ < 2 * k + 1 := by omega
  refine ⟨j₀ + c₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have hdiv : D * (z / D) + c = z := Int.mul_ediv_add_emod z D
  refine ⟨-x₀ - 2 * (z / D), ?_⟩
  push_cast [hc₀_eq]
  dsimp only [z, D] at hdiv ⊢
  linear_combination 2 * hdiv

/-- On any full period `[j₀, j₀ + d)` of length `d` (`Odd d`), the number of `a` with
`(d : ℤ) ∣ x₀ + 2 * a` is exactly `1`. -/
lemma card_filter_dvd_Ico_period {d j₀ : ℕ} (hd : Odd d) (x₀ : ℤ) :
    ((Finset.Ico j₀ (j₀ + d)).filter (fun a : ℕ => (d : ℤ) ∣ x₀ + 2 * (a : ℤ))).card = 1 := by
  have hle : ((Finset.Ico j₀ (j₀ + d)).filter (fun a : ℕ => (d : ℤ) ∣ x₀ + 2 * (a : ℤ))).card ≤ 1 :=
    card_filter_dvd_Ico_le_one hd le_rfl x₀
  obtain ⟨a, ha_mem, ha_dvd⟩ := exists_dvd_Ico_period hd x₀
  have hpos : 0 < ((Finset.Ico j₀ (j₀ + d)).filter (fun a : ℕ => (d : ℤ) ∣ x₀ + 2 * (a : ℤ))).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_mem, ha_dvd⟩⟩
  omega

/-- Recursive `m`-fold box convolution count of multiples of `d`:
`boxCount d H m x₀ = #{(a₁, ..., a_m) ∈ [0, H)^m : d ∣ x₀ + 2(a₁ + ... + a_m)}`. -/
def boxCount (d H : ℕ) : ℕ → ℤ → ℝ
  | 0, x₀ => if (d : ℤ) ∣ x₀ then 1 else 0
  | m + 1, x₀ => ∑ a ∈ Finset.range H, boxCount d H m (x₀ + 2 * (a : ℤ))

/-- On any full period `[j₀, j₀ + d)` of length `d` (`Odd d`), summing `boxCount d H m (x₀ + 2 * a)`
over `a ∈ [j₀, j₀ + d)` gives `H ^ m` for every `m : ℕ` and `x₀ : ℤ`. -/
lemma sum_boxCount_period {d H : ℕ} (hd : Odd d) :
    ∀ m : ℕ, ∀ j₀ : ℕ, ∀ x₀ : ℤ,
      ∑ a ∈ Finset.Ico j₀ (j₀ + d), boxCount d H m (x₀ + 2 * (a : ℤ)) = (H : ℝ) ^ m
  | 0, j₀, x₀ => by
    simp only [boxCount, pow_zero, ← Finset.sum_filter]
    have hcard := @card_filter_dvd_Ico_period d j₀ hd x₀
    simp [hcard]
  | m + 1, j₀, x₀ => by
    simp only [boxCount]
    rw [Finset.sum_comm]
    have hcongr : ∀ b ∈ Finset.range H,
        ∑ a ∈ Finset.Ico j₀ (j₀ + d), boxCount d H m (x₀ + 2 * (a : ℤ) + 2 * (b : ℤ)) = (H : ℝ) ^ m := by
      intro b _
      have heq : ∀ a : ℕ, x₀ + 2 * (a : ℤ) + 2 * (b : ℤ) = (x₀ + 2 * (b : ℤ)) + 2 * (a : ℤ) := by
        intro a; ring
      simp_rw [heq]
      exact sum_boxCount_period hd m j₀ (x₀ + 2 * (b : ℤ))
    rw [Finset.sum_congr rfl hcongr]
    simp [pow_succ']

/-- Summing `boxCount d H m (x₀ + 2 * a)` over `q * d` consecutive integers `[0, q * d)`
gives `q * H ^ m`. -/
lemma sum_boxCount_mul_period {d H : ℕ} (hd : Odd d) (m : ℕ) :
    ∀ q : ℕ, ∀ x₀ : ℤ,
      ∑ a ∈ Finset.range (q * d), boxCount d H m (x₀ + 2 * (a : ℤ)) = (q : ℝ) * (H : ℝ) ^ m
  | 0, x₀ => by simp
  | q + 1, x₀ => by
    have hsplit : q * d ≤ (q + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ q)
    rw [← Finset.sum_range_add_sum_Ico _ hsplit]
    have h_ico : (q + 1) * d = q * d + d := by ring
    rw [h_ico, sum_boxCount_mul_period hd m q x₀, sum_boxCount_period hd m (q * d) x₀]
    push_cast
    ring

/-- Base case (`m = 1`) of the box convolution remainder bound:
`|boxCount d H 1 x₀ - H / d| ≤ 1`. -/
lemma abs_boxCount_one_sub_le {d H : ℕ} (hd : Odd d) (x₀ : ℤ) :
    |boxCount d H 1 x₀ - (H : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : 0 < d := hd.pos
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  set q := H / d
  set r := H % d
  have hH_eq : q * d + r = H := by
    dsimp only [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod H d
  have hle : q * d ≤ H := by omega
  change |∑ a ∈ Finset.range H, boxCount d H 0 (x₀ + 2 * (a : ℤ)) - (H : ℝ) / (d : ℝ)| ≤ 1
  rw [← Finset.sum_range_add_sum_Ico _ hle, sum_boxCount_mul_period hd 0 q x₀]
  simp only [boxCount, pow_zero, mul_one]
  have h_ico_eq : Finset.Ico (q * d) H = Finset.Ico (q * d) (q * d + r) := by rw [← hH_eq]
  rw [h_ico_eq]
  set δ : ℕ := ((Finset.Ico (q * d) (q * d + r)).filter (fun a : ℕ => (d : ℤ) ∣ x₀ + 2 * (a : ℤ))).card
  have h2 : ∑ a ∈ Finset.Ico (q * d) (q * d + r), (if (d : ℤ) ∣ x₀ + 2 * (a : ℤ) then (1 : ℝ) else 0) = (δ : ℝ) := by
    simp [δ]
  rw [h2]
  have hr_lt : r < d := Nat.mod_lt H hd_pos
  have hδ_le : δ ≤ 1 := card_filter_dvd_Ico_le_one hd (le_of_lt hr_lt) x₀
  have hH_real : (H : ℝ) = (q : ℝ) * (d : ℝ) + (r : ℝ) := by exact_mod_cast hH_eq.symm
  have hdiv_real : (H : ℝ) / (d : ℝ) = (q : ℝ) + (r : ℝ) / (d : ℝ) := by
    rw [hH_real, add_div, mul_div_cancel_right₀ (q : ℝ) (ne_of_gt hd_real_pos)]
  rw [hdiv_real]
  have hr_div_nonneg : 0 ≤ (r : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hd_real_pos)
  have hr_div_le : (r : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_real_pos]
    have : r ≤ d := le_of_lt hr_lt
    exact_mod_cast this
  have hδ_real_nonneg : 0 ≤ (δ : ℝ) := Nat.cast_nonneg δ
  have hδ_real_le : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ_le
  rw [abs_le]
  constructor <;> linarith

/-- Exact `m`-Fold Box Convolution Remainder Bound:
For any `m ≥ 1`, any `Odd d`, any box side `H`, and any starting point `x₀ : ℤ`,
`|boxCount d H m x₀ - H ^ m / d| ≤ (H % d) ^ (m - 1)`. -/
theorem abs_boxCount_sub_le_mod_pow {d H : ℕ} (hd : Odd d) :
    ∀ m : ℕ, 1 ≤ m → ∀ x₀ : ℤ,
      |boxCount d H m x₀ - (H : ℝ) ^ m / (d : ℝ)| ≤ ((H % d : ℕ) : ℝ) ^ (m - 1)
  | 0, hm, _ => by omega
  | 1, _, x₀ => by
    simpa using abs_boxCount_one_sub_le hd x₀
  | m + 2, _, x₀ => by
    have hd_pos : 0 < d := hd.pos
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    set q := H / d
    set r := H % d
    have hH_eq : q * d + r = H := by
      dsimp only [q, r]
      rw [mul_comm]
      exact Nat.div_add_mod H d
    have hle : q * d ≤ H := by omega
    change |∑ a ∈ Finset.range H, boxCount d H (m + 1) (x₀ + 2 * (a : ℤ)) - (H : ℝ) ^ (m + 2) / (d : ℝ)| ≤ (r : ℝ) ^ (m + 1)
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    rw [sum_boxCount_mul_period hd (m + 1) q x₀]
    have hH_real : (H : ℝ) = (q : ℝ) * (d : ℝ) + (r : ℝ) := by exact_mod_cast hH_eq.symm
    have hpow_div : (H : ℝ) ^ (m + 2) / (d : ℝ) =
        (q : ℝ) * (H : ℝ) ^ (m + 1) + (r : ℝ) * ((H : ℝ) ^ (m + 1) / (d : ℝ)) := by
      calc (H : ℝ) ^ (m + 2) / (d : ℝ)
          = ((q : ℝ) * (d : ℝ) + (r : ℝ)) * (H : ℝ) ^ (m + 1) / (d : ℝ) := by
            rw [← hH_real, pow_succ']
        _ = (q : ℝ) * (H : ℝ) ^ (m + 1) + (r : ℝ) * ((H : ℝ) ^ (m + 1) / (d : ℝ)) := by
            field_simp
    have h_ico_end : H = q * d + r := hH_eq.symm
    rw [hpow_div]
    have hsub_eq :
        (q : ℝ) * (H : ℝ) ^ (m + 1) + (∑ a ∈ Finset.Ico (q * d) H, boxCount d H (m + 1) (x₀ + 2 * (a : ℤ))) -
          ((q : ℝ) * (H : ℝ) ^ (m + 1) + (r : ℝ) * ((H : ℝ) ^ (m + 1) / (d : ℝ))) =
        ∑ a ∈ Finset.Ico (q * d) (q * d + r),
          (boxCount d H (m + 1) (x₀ + 2 * (a : ℤ)) - (H : ℝ) ^ (m + 1) / (d : ℝ)) := by
      rw [← h_ico_end, Finset.sum_sub_distrib]
      simp [h_ico_end]
    rw [hsub_eq]
    calc |∑ a ∈ Finset.Ico (q * d) (q * d + r),
            (boxCount d H (m + 1) (x₀ + 2 * (a : ℤ)) - (H : ℝ) ^ (m + 1) / (d : ℝ))|
        ≤ ∑ a ∈ Finset.Ico (q * d) (q * d + r),
            |boxCount d H (m + 1) (x₀ + 2 * (a : ℤ)) - (H : ℝ) ^ (m + 1) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Ico (q * d) (q * d + r), (r : ℝ) ^ m := by
          apply Finset.sum_le_sum
          intro a _
          exact abs_boxCount_sub_le_mod_pow hd (m + 1) (by omega) (x₀ + 2 * (a : ℤ))
      _ = (r : ℝ) ^ (m + 1) := by
          simp [pow_succ']

/-- Sieve term `1_{d ∣ x} * 1_{gcd(x / d, P_odd(z)) = 1}` for `d, z, x : ℕ`. -/
def oddSieveTerm (d z x : ℕ) : ℝ :=
  if d ∣ x then oddCoprimeInd (x / d) z else 0

lemma oddPrimorial_two : oddPrimorial 2 = 1 := by
  simp [oddPrimorial, oddPrimesUpTo, oddPrimesIn]

lemma oddEulerProd_two : oddEulerProd 2 = 1 := by
  simp [oddEulerProd, oddPrimesUpTo, oddPrimesIn]

lemma oddSieveTerm_two (d x : ℕ) :
    oddSieveTerm d 2 x = if d ∣ x then 1 else 0 := by
  unfold oddSieveTerm oddCoprimeInd
  rw [oddPrimorial_two]
  simp

lemma oddSieveTerm_succ {d b x : ℕ} (hd : 0 < d) (hb : 2 ≤ b) :
    oddSieveTerm d (b + 1) x =
      if (b + 1).Prime ∧ b + 1 ≠ 2 then
        oddSieveTerm d b x - oddSieveTerm (d * (b + 1)) b x
      else oddSieveTerm d b x := by
  by_cases h : (b + 1).Prime ∧ b + 1 ≠ 2
  · rw [if_pos h]
    unfold oddSieveTerm
    by_cases hdvd : d ∣ x
    · obtain ⟨w, rfl⟩ := hdvd
      have hdvd' : d ∣ d * w := dvd_mul_right d w
      simp only [if_pos hdvd', oddCoprimeInd_succ (d * w / d) b hb, if_pos h]
      have hdiv_d : d * w / d = w := Nat.mul_div_right w hd
      rw [hdiv_d]
      have hdvd_mul_iff : d * (b + 1) ∣ d * w ↔ b + 1 ∣ w :=
        mul_dvd_mul_iff_left (ne_of_gt hd)
      by_cases hbw : b + 1 ∣ w
      · rw [if_pos hbw, if_pos (hdvd_mul_iff.mpr hbw)]
        have hdiv_mul : d * w / (d * (b + 1)) = w / (b + 1) := by
          rw [← Nat.div_div_eq_div_mul, hdiv_d]
        rw [hdiv_mul]
      · rw [if_neg hbw, if_neg (mt hdvd_mul_iff.mp hbw)]
    · have hnot_mul : ¬(d * (b + 1) ∣ x) := fun hc => hdvd (dvd_of_mul_right_dvd hc)
      simp only [if_neg hdvd, if_neg hnot_mul, sub_zero]
  · rw [if_neg h]
    unfold oddSieveTerm
    by_cases hdvd : d ∣ x
    · simp only [if_pos hdvd, oddCoprimeInd_succ (x / d) b hb, if_neg h]
    · simp only [if_neg hdvd]

/-- Complete-period / inclusion-exclusion remainder bound on any contiguous interval of `H`
consecutive odd integers `x₀ + 2 * a` (`a ∈ [0, H)`):
`|∑_{a < H} oddSieveTerm d z (x₀ + 2 * a) - (H / d) * oddEulerProd z| ≤ 2 ^ (z - 2)`. -/
theorem abs_sum_oddSieveTerm_sub_le {d H x₀ : ℕ} (hd : Odd d) :
    ∀ z : ℕ, 2 ≤ z →
      |∑ a ∈ Finset.range H, oddSieveTerm d z (x₀ + 2 * a) -
        ((H : ℝ) / (d : ℝ)) * oddEulerProd z| ≤ (2 : ℝ) ^ (z - 2) := by
  intro z hz
  induction z generalizing d with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hz with h_eq | hlt
    · have hb1 : b = 1 := by omega
      subst hb1
      simp only [oddSieveTerm_two, oddEulerProd_two, mul_one,
        Nat.reduceAdd, Nat.sub_self, pow_zero]
      have hbox : ∑ a ∈ Finset.range H, (if d ∣ x₀ + 2 * a then (1 : ℝ) else 0) =
          boxCount d H 1 (x₀ : ℤ) := by
        simp only [boxCount]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hdvd_iff : d ∣ x₀ + 2 * a ↔ (d : ℤ) ∣ (x₀ : ℤ) + 2 * (a : ℤ) := by
          rw [← Int.natCast_dvd_natCast]
          push_cast
          rfl
        simp [hdvd_iff]
      rw [hbox]
      exact abs_boxCount_one_sub_le hd (x₀ : ℤ)
    · have hb2 : 2 ≤ b := Nat.le_of_lt_succ hlt
      have hd_pos : 0 < d := hd.pos
      have hcongr : ∀ a ∈ Finset.range H,
          oddSieveTerm d (b + 1) (x₀ + 2 * a) =
            if (b + 1).Prime ∧ b + 1 ≠ 2 then
              oddSieveTerm d b (x₀ + 2 * a) - oddSieveTerm (d * (b + 1)) b (x₀ + 2 * a)
            else oddSieveTerm d b (x₀ + 2 * a) := by
        intro a _
        exact oddSieveTerm_succ hd_pos hb2
      rw [Finset.sum_congr rfl hcongr, oddEulerProd_succ b hb2]
      by_cases h : (b + 1).Prime ∧ b + 1 ≠ 2
      · simp only [if_pos h, Finset.sum_sub_distrib]
        have hb1_odd : Odd (b + 1) := h.1.odd_of_ne_two h.2
        have hdmul_odd : Odd (d * (b + 1)) := hd.mul hb1_odd
        have ih1 := ih hd hb2
        have ih2 := ih hdmul_odd hb2
        have hd_real_ne : (d : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
        have hb1_real_ne : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmain : ((H : ℝ) / (d : ℝ)) * (oddEulerProd b * (1 - 1 / ((b + 1 : ℕ) : ℝ))) =
            ((H : ℝ) / (d : ℝ)) * oddEulerProd b -
              ((H : ℝ) / ((d * (b + 1) : ℕ) : ℝ)) * oddEulerProd b := by
          push_cast
          field_simp
        rw [hmain]
        set S₁ := ∑ a ∈ Finset.range H, oddSieveTerm d b (x₀ + 2 * a)
        set S₂ := ∑ a ∈ Finset.range H, oddSieveTerm (d * (b + 1)) b (x₀ + 2 * a)
        set M₁ := ((H : ℝ) / (d : ℝ)) * oddEulerProd b
        set M₂ := ((H : ℝ) / ((d * (b + 1) : ℕ) : ℝ)) * oddEulerProd b
        have hsplit : (S₁ - S₂) - (M₁ - M₂) = (S₁ - M₁) - (S₂ - M₂) := by ring
        rw [hsplit]
        have hpow : (2 : ℝ) ^ (b + 1 - 2) = (2 : ℝ) ^ (b - 2) + (2 : ℝ) ^ (b - 2) := by
          have hsub : b + 1 - 2 = (b - 2) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hpow]
        calc |(S₁ - M₁) - (S₂ - M₂)|
            ≤ |S₁ - M₁| + |S₂ - M₂| := abs_sub _ _
          _ ≤ (2 : ℝ) ^ (b - 2) + (2 : ℝ) ^ (b - 2) := add_le_add ih1 ih2
      · simp only [if_neg h]
        have ih1 := ih hd hb2
        have hpow_le : (2 : ℝ) ^ (b - 2) ≤ (2 : ℝ) ^ (b + 1 - 2) := by
          have hsub : b + 1 - 2 = (b - 2) + 1 := by omega
          rw [hsub, pow_succ]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (b - 2) := by positivity
          linarith
        exact le_trans ih1 hpow_le

lemma card_oddPrimesUpTo_two : (oddPrimesUpTo 2).card = 0 := by
  simp [oddPrimesUpTo, oddPrimesIn]

lemma card_oddPrimesUpTo_succ (b : ℕ) (hb : 2 ≤ b) :
    (oddPrimesUpTo (b + 1)).card =
      if (b + 1).Prime ∧ b + 1 ≠ 2 then (oddPrimesUpTo b).card + 1
      else (oddPrimesUpTo b).card := by
  unfold oddPrimesUpTo
  rw [oddPrimesIn_succ 2 b hb]
  split_ifs with h
  · have hnot_mem : b + 1 ∉ oddPrimesIn 2 b := by
      rw [mem_oddPrimesIn]; omega
    exact Finset.card_insert_of_notMem hnot_mem
  · rfl

/-- Sharpened inclusion-exclusion remainder bound:
`|∑_{a < H} oddSieveTerm d z (x₀ + 2 * a) - (H / d) * oddEulerProd z| ≤ 2 ^ (oddPrimesUpTo z).card`. -/
theorem abs_sum_oddSieveTerm_sub_le_pow_card {d H x₀ : ℕ} (hd : Odd d) :
    ∀ z : ℕ, 2 ≤ z →
      |∑ a ∈ Finset.range H, oddSieveTerm d z (x₀ + 2 * a) -
        ((H : ℝ) / (d : ℝ)) * oddEulerProd z| ≤ (2 : ℝ) ^ (oddPrimesUpTo z).card := by
  intro z hz
  induction z generalizing d with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hz with h_eq | hlt
    · have hb1 : b = 1 := by omega
      subst hb1
      simp only [oddSieveTerm_two, oddEulerProd_two, mul_one,
        Nat.reduceAdd, card_oddPrimesUpTo_two, pow_zero]
      have hbox : ∑ a ∈ Finset.range H, (if d ∣ x₀ + 2 * a then (1 : ℝ) else 0) =
          boxCount d H 1 (x₀ : ℤ) := by
        simp only [boxCount]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hdvd_iff : d ∣ x₀ + 2 * a ↔ (d : ℤ) ∣ (x₀ : ℤ) + 2 * (a : ℤ) := by
          rw [← Int.natCast_dvd_natCast]
          push_cast
          rfl
        simp [hdvd_iff]
      rw [hbox]
      exact abs_boxCount_one_sub_le hd (x₀ : ℤ)
    · have hb2 : 2 ≤ b := Nat.le_of_lt_succ hlt
      have hd_pos : 0 < d := hd.pos
      have hcongr : ∀ a ∈ Finset.range H,
          oddSieveTerm d (b + 1) (x₀ + 2 * a) =
            if (b + 1).Prime ∧ b + 1 ≠ 2 then
              oddSieveTerm d b (x₀ + 2 * a) - oddSieveTerm (d * (b + 1)) b (x₀ + 2 * a)
            else oddSieveTerm d b (x₀ + 2 * a) := by
        intro a _
        exact oddSieveTerm_succ hd_pos hb2
      rw [Finset.sum_congr rfl hcongr, oddEulerProd_succ b hb2, card_oddPrimesUpTo_succ b hb2]
      by_cases h : (b + 1).Prime ∧ b + 1 ≠ 2
      · simp only [if_pos h, Finset.sum_sub_distrib]
        have hb1_odd : Odd (b + 1) := h.1.odd_of_ne_two h.2
        have hdmul_odd : Odd (d * (b + 1)) := hd.mul hb1_odd
        have ih1 := ih hd hb2
        have ih2 := ih hdmul_odd hb2
        have hmain : ((H : ℝ) / (d : ℝ)) * (oddEulerProd b * (1 - 1 / ((b + 1 : ℕ) : ℝ))) =
            ((H : ℝ) / (d : ℝ)) * oddEulerProd b -
              ((H : ℝ) / ((d * (b + 1) : ℕ) : ℝ)) * oddEulerProd b := by
          push_cast
          field_simp
        rw [hmain]
        set S₁ := ∑ a ∈ Finset.range H, oddSieveTerm d b (x₀ + 2 * a)
        set S₂ := ∑ a ∈ Finset.range H, oddSieveTerm (d * (b + 1)) b (x₀ + 2 * a)
        set M₁ := ((H : ℝ) / (d : ℝ)) * oddEulerProd b
        set M₂ := ((H : ℝ) / ((d * (b + 1) : ℕ) : ℝ)) * oddEulerProd b
        have hsplit : (S₁ - S₂) - (M₁ - M₂) = (S₁ - M₁) - (S₂ - M₂) := by ring
        rw [hsplit, pow_succ]
        have hpow : (2 : ℝ) ^ (oddPrimesUpTo b).card * 2 =
            (2 : ℝ) ^ (oddPrimesUpTo b).card + (2 : ℝ) ^ (oddPrimesUpTo b).card := by ring
        rw [hpow]
        calc |(S₁ - M₁) - (S₂ - M₂)|
            ≤ |S₁ - M₁| + |S₂ - M₂| := abs_sub _ _
          _ ≤ (2 : ℝ) ^ (oddPrimesUpTo b).card + (2 : ℝ) ^ (oddPrimesUpTo b).card := add_le_add ih1 ih2
      · simp only [if_neg h]
        exact ih hd hb2

lemma oddSieveTerm_nonneg (d z x : ℕ) : 0 ≤ oddSieveTerm d z x := by
  unfold oddSieveTerm
  split_ifs
  · exact oddCoprimeInd_nonneg (x / d) z
  · norm_num

lemma oddSieveTerm_le_one (d z x : ℕ) : oddSieveTerm d z x ≤ 1 := by
  unfold oddSieveTerm
  split_ifs
  · exact oddCoprimeInd_le_one (x / d) z
  · norm_num

lemma oddSieveTerm_antitone (d x : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    oddSieveTerm d b x ≤ oddSieveTerm d a x := by
  unfold oddSieveTerm
  split_ifs
  · exact oddCoprimeInd_antitone (x / d) ha hle
  · norm_num

theorem oddSieveTerm_telescoping {d x a b : ℕ} (hd : 0 < d) (ha : 2 ≤ a) (hle : a ≤ b) :
    oddSieveTerm d a x - oddSieveTerm d b x =
      ∑ p ∈ oddPrimesIn a b, oddSieveTerm (d * p) (p - 1) x := by
  unfold oddSieveTerm
  by_cases hdvd : d ∣ x
  · obtain ⟨w, rfl⟩ := hdvd
    have hdvd' : d ∣ d * w := dvd_mul_right d w
    have hdiv_d : d * w / d = w := Nat.mul_div_right w hd
    simp only [if_pos hdvd', hdiv_d]
    rw [buchstab_telescoping w ha hle]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hdvd_mul_iff : d * p ∣ d * w ↔ p ∣ w := mul_dvd_mul_iff_left (ne_of_gt hd)
    by_cases hpw : p ∣ w
    · rw [if_pos hpw, if_pos (hdvd_mul_iff.mpr hpw)]
      have hdiv_mul : d * w / (d * p) = w / p := by
        rw [← Nat.div_div_eq_div_mul, hdiv_d]
      rw [hdiv_mul]
    · rw [if_neg hpw, if_neg (mt hdvd_mul_iff.mp hpw)]
  · simp only [if_neg hdvd, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro p _
    have hnot : ¬(d * p ∣ x) := fun hc => hdvd (dvd_of_mul_right_dvd hc)
    simp [if_neg hnot]

theorem oddSieveTerm_upper_step {d x a b : ℕ} (hd : 0 < d) (ha : 2 ≤ a) (hle : a ≤ b)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p ∈ oddPrimesIn a b, 2 ≤ z₁ p)
    (hz₁_high : ∀ p ∈ oddPrimesIn a b, z₁ p ≤ p - 1) :
    oddSieveTerm d a x - oddSieveTerm d b x ≤
      ∑ p ∈ oddPrimesIn a b, oddSieveTerm (d * p) (z₁ p) x := by
  rw [oddSieveTerm_telescoping hd ha hle]
  apply Finset.sum_le_sum
  intro p hp
  exact oddSieveTerm_antitone (d * p) x (hz₁_low p hp) (hz₁_high p hp)

/-- Periodic reduction from an arbitrary integer start `a : ℤ` to an odd positive natural number
`x₀ : ℕ`: if every progression `x₀ + 2 * b` (`b < H`) with `Odd x₀` contains an element coprime
to `n`, then every integer interval `[a, a + 2 * H + 1)` contains an element coprime to `n`. -/
theorem exists_coprime_int_of_odd_nat {n H : ℕ} (hn : 0 < n)
    (hodd : ∀ x₀ : ℕ, Odd x₀ → ∃ b ∈ Finset.range H, (x₀ + 2 * b).Coprime n) :
    ∀ a : ℤ, ∃ i : ℕ, i < 2 * H + 1 ∧ (a + i).natAbs.Coprime n := by
  intro a
  set δ : ℕ := if Odd a then 0 else 1
  have hδ_le : δ ≤ 1 := by
    unfold δ; split_ifs <;> omega
  have haδ_odd : Odd (a + (δ : ℤ)) := by
    unfold δ
    split_ifs with h
    · simpa using h
    · rcases Int.even_or_odd a with ⟨k, rfl⟩ | hodd_a
      · exact ⟨k, by ring⟩
      · exact absurd hodd_a h
  set t : ℕ := a.natAbs + 1
  set z₀ : ℤ := a + (δ : ℤ) + 2 * (n : ℤ) * (t : ℤ)
  have hz₀_pos : 0 ≤ z₀ := by
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have ht : -a ≤ (t : ℤ) := by
      dsimp [t]; omega
    have hδ0 : (0 : ℤ) ≤ (δ : ℤ) := by positivity
    have ht0 : (0 : ℤ) ≤ (t : ℤ) := by positivity
    nlinarith
  set x₀ : ℕ := z₀.toNat
  have hx₀_eq : (x₀ : ℤ) = z₀ := Int.toNat_of_nonneg hz₀_pos
  have hx₀_odd : Odd x₀ := by
    rw [← Int.odd_coe_nat, hx₀_eq]
    obtain ⟨m, hm⟩ := haδ_odd
    refine ⟨m + (n : ℤ) * (t : ℤ), ?_⟩
    push_cast [z₀]
    linarith
  obtain ⟨b, hb_mem, hcop⟩ := hodd x₀ hx₀_odd
  have hb_lt : b < H := Finset.mem_range.mp hb_mem
  refine ⟨2 * b + δ, by omega, ?_⟩
  rw [Nat.Coprime]
  set g := (a + ((2 * b + δ : ℕ) : ℤ)).natAbs.gcd n
  have hg_dvd_left : (g : ℤ) ∣ a + ((2 * b + δ : ℕ) : ℤ) := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact Nat.gcd_dvd_left _ _
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right _ _
  have hg_dvd_n_int : (g : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hg_dvd_n
  have hrel : ((x₀ + 2 * b : ℕ) : ℤ) = (a + ((2 * b + δ : ℕ) : ℤ)) + (n : ℤ) * (2 * (t : ℤ)) := by
    push_cast
    linarith [hx₀_eq]
  have hg_dvd_x : g ∣ x₀ + 2 * b := by
    rw [← Int.natCast_dvd_natCast, hrel]
    exact dvd_add hg_dvd_left (dvd_mul_of_dvd_left hg_dvd_n_int _)
  have hg_dvd_one : g ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hg_dvd_x hg_dvd_n
  exact Nat.eq_one_of_dvd_one hg_dvd_one

end Erdos970
