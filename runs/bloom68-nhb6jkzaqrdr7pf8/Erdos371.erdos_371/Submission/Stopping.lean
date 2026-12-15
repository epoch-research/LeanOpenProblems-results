import Submission.Mertens

/-!
# Exact Decreasing Stopping-Time Bijection for Erdős Problem 371

This module formalizes the 6-line recursive decreasing stopping-time prefix `stoppingPrefix X n`
($\bigstar\bigstar\text{MAGIC}\bigstar\bigstar$). By stripping `n.minFac` (the smallest prime factor)
from the bottom, `stoppingPrefix X n` computes the exact first prefix $a = q_1 \cdots q_s$ of the
decreasing prime factorization $q_1 \ge q_2 \ge \dots \ge q_k$ of $n$ that satisfies
$a \cdot P^-(a) \ge X$, without ever sorting prime factors.

For every $n \in (X/2, X]$, setting $a = \text{stoppingPrefix } X\ n$ and $m = n / a$ gives an
exact bijection onto pairs $(a, m)$ with $a \in \mathcal{A}(X)$ and $m \in (X/(2a), X/a]$ where:
1. $P(n) = P(a)$ depends **only** on $a$ and is independent of $m$, and
2. $m$ ranges over a **100% unconstrained interval of integers** $[1, X/a]$ because
   $m \le X / a \le a.\text{minFac}$ automatically forces all prime factors of $m$ to be $\le a.\text{minFac}$.
-/

open Filter Topology BigOperators Set

namespace Erdos371

/-- For `n ≥ 2`, `n / n.minFac < n`. -/
lemma div_minFac_lt {n : ℕ} (hn : 2 ≤ n) : n / n.minFac < n :=
  Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

/-- For `a, b ≥ 2`, `(a * b).minFac = min a.minFac b.minFac`. -/
lemma minFac_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (a * b).minFac = min a.minFac b.minFac := by
  have hab : 2 ≤ a * b := by nlinarith
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        (dvd_mul_of_dvd_left (Nat.minFac_dvd a) b)
    · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        (dvd_mul_of_dvd_right (Nat.minFac_dvd b) a)
  · have hp : (a * b).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : (a * b).minFac ∣ a * b := Nat.minFac_dvd (a * b)
    rcases hp.dvd_mul.mp hdvd with hda | hdb
    · exact (min_le_left _ _).trans (Nat.minFac_le_of_dvd hp.two_le hda)
    · exact (min_le_right _ _).trans (Nat.minFac_le_of_dvd hp.two_le hdb)

/-- For `n ≥ 2`, `n.minFac ≤ P n`. -/
lemma minFac_le_P {n : ℕ} (hn : 2 ≤ n) : n.minFac ≤ P n := by
  have hp : (P n).Prime := prime_P hn
  exact Nat.minFac_le_of_dvd hp.two_le (P_dvd n)

/-- Stripping `n.minFac` preserves `P n` whenever `n / n.minFac ≥ 2`. -/
lemma P_div_minFac {n : ℕ} (hn : 2 ≤ n) (hdiv : 2 ≤ n / n.minFac) :
    P (n / n.minFac) = P n := by
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have h1 : P n = max (P n.minFac) (P (n / n.minFac)) := by
    conv_lhs => rw [← hmul]
    exact P_mul hp.ne_zero (by omega)
  have hPmin : P n.minFac = n.minFac := Nat.Prime.maxPrimeFac_eq_self hp
  have hmin_le : n.minFac ≤ (n / n.minFac).minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd (n / n.minFac)).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
  rw [h1, hPmin]
  symm
  exact max_eq_right (hmin_le.trans (minFac_le_P hdiv))

/-- The 6-line recursive decreasing stopping prefix at scale `X`. -/
def stoppingPrefix (X : ℕ) (n : ℕ) : ℕ :=
  if _h : 2 ≤ n then
    let a' := stoppingPrefix X (n / n.minFac)
    if 2 ≤ a' ∧ X ≤ a' * a'.minFac then a' else n
  else 1
termination_by n
decreasing_by exact div_minFac_lt _h

lemma stoppingPrefix_of_lt_two (X : ℕ) {n : ℕ} (hn : n < 2) :
    stoppingPrefix X n = 1 := by
  rw [stoppingPrefix, dif_neg (not_le_of_gt hn)]

lemma stoppingPrefix_of_two_le (X : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    stoppingPrefix X n =
      let a' := stoppingPrefix X (n / n.minFac)
      if 2 ≤ a' ∧ X ≤ a' * a'.minFac then a' else n := by
  rw [stoppingPrefix, dif_pos hn]

/-- `stoppingPrefix X n` always divides `n`. -/
theorem stoppingPrefix_dvd (X : ℕ) : ∀ n : ℕ, stoppingPrefix X n ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · rw [stoppingPrefix_of_lt_two X hn]
      exact one_dvd n
    · rw [stoppingPrefix_of_two_le X hn]
      dsimp only
      split_ifs with hcond
      · exact (ih (n / n.minFac) (div_minFac_lt hn)).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
      · exact dvd_rfl

/-- For `n ≥ 2`, `2 ≤ stoppingPrefix X n`. -/
theorem two_le_stoppingPrefix (X : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ stoppingPrefix X n := by
  rw [stoppingPrefix_of_two_le X hn]
  dsimp only
  split_ifs with hcond
  · exact hcond.1
  · exact hn

/-- `stoppingPrefix X n` has the exact same largest prime factor `P` as `n`. -/
theorem P_stoppingPrefix (X : ℕ) : ∀ {n : ℕ}, 2 ≤ n → P (stoppingPrefix X n) = P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [stoppingPrefix_of_two_le X hn]
    dsimp only
    split_ifs with hcond
    · have hdiv2 : 2 ≤ n / n.minFac := by
        by_contra hlt
        have h1 : stoppingPrefix X (n / n.minFac) = 1 :=
          stoppingPrefix_of_lt_two X (not_le.mp hlt)
        linarith [hcond.1]
      rw [ih (n / n.minFac) (div_minFac_lt hn) hdiv2, P_div_minFac hn hdiv2]
    · rfl

/-- If `n ≥ 2` and `X ≤ n * n.minFac`, then `a = stoppingPrefix X n` satisfies `X ≤ a * a.minFac`. -/
theorem le_mul_minFac_stoppingPrefix (X : ℕ) {n : ℕ} (hn : 2 ≤ n) (hX : X ≤ n * n.minFac) :
    X ≤ stoppingPrefix X n * (stoppingPrefix X n).minFac := by
  rw [stoppingPrefix_of_two_le X hn]
  dsimp only
  split_ifs with hcond
  · exact hcond.2
  · exact hX

/-- `stoppingPrefix X` is idempotent: `stoppingPrefix X (stoppingPrefix X n) = stoppingPrefix X n`. -/
theorem stoppingPrefix_idem (X : ℕ) :
    ∀ n : ℕ, stoppingPrefix X (stoppingPrefix X n) = stoppingPrefix X n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · rw [stoppingPrefix_of_lt_two X hn, stoppingPrefix_of_lt_two X (by decide)]
    · rw [stoppingPrefix_of_two_le X hn]
      dsimp only
      split_ifs with hcond
      · exact ih (n / n.minFac) (div_minFac_lt hn)
      · rw [stoppingPrefix_of_two_le X hn]
        dsimp only
        rw [if_neg hcond]

/-- Key inverse property: if `a` is a stopping prefix (`2 ≤ a`, `X ≤ a * a.minFac`,
`stoppingPrefix X a = a`), then for EVERY integer `m` with `1 ≤ m` and `(P m : ℝ) ≤ a.minFac`
(in particular for EVERY `1 ≤ m ≤ a.minFac`), `stoppingPrefix X (a * m) = a`. -/
theorem stoppingPrefix_mul_of_P_le_minFac (X : ℕ) {a : ℕ}
    (ha2 : 2 ≤ a) (haX : X ≤ a * a.minFac) (ha_id : stoppingPrefix X a = a) :
    ∀ m : ℕ, 1 ≤ m → P m ≤ a.minFac → stoppingPrefix X (a * m) = a := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hPm
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · simpa using ha_id
    · have ham2 : 2 ≤ a * m := by nlinarith
      have hm_min : m.minFac ≤ a.minFac := (minFac_le_P hm2).trans hPm
      have hmin_mul : (a * m).minFac = m.minFac := by
        rw [minFac_mul ha2 hm2, min_eq_right hm_min]
      have hdiv_eq : (a * m) / (a * m).minFac = a * (m / m.minFac) := by
        rw [hmin_mul, Nat.mul_div_assoc a (Nat.minFac_dvd m)]
      have hm'_lt : m / m.minFac < m := div_minFac_lt hm2
      have hm'_ge1 : 1 ≤ m / m.minFac :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m))
          (Nat.minFac_prime (by omega)).pos
      have hm'_P : P (m / m.minFac) ≤ a.minFac :=
        (P_le_of_dvd (by omega) (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))).trans hPm
      have ha' : stoppingPrefix X ((a * m) / (a * m).minFac) = a := by
        rw [hdiv_eq]
        exact ih (m / m.minFac) hm'_lt hm'_ge1 hm'_P
      rw [stoppingPrefix_of_two_le X ham2]
      dsimp only
      rw [ha', if_pos ⟨ha2, haX⟩]

/-- Specialization to unconstrained integers `1 ≤ m ≤ a.minFac` (including all `1 ≤ m ≤ X / a`). -/
theorem stoppingPrefix_mul_of_le_minFac (X : ℕ) {a m : ℕ}
    (ha2 : 2 ≤ a) (haX : X ≤ a * a.minFac) (ha_id : stoppingPrefix X a = a)
    (hm1 : 1 ≤ m) (hm_le : m ≤ a.minFac) :
    stoppingPrefix X (a * m) = a :=
  stoppingPrefix_mul_of_P_le_minFac X ha2 haX ha_id m hm1 ((P_le_self m).trans hm_le)

/-- The set of stopping prefixes `a ∈ [2, X]` at scale `X`. -/
def stoppingSet (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun a => X ≤ a * a.minFac ∧ stoppingPrefix X a = a)

lemma mem_stoppingSet_iff {X a : ℕ} :
    a ∈ stoppingSet X ↔ 2 ≤ a ∧ a ≤ X ∧ X ≤ a * a.minFac ∧ stoppingPrefix X a = a := by
  simp only [stoppingSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- For every `n ∈ Ioc (X / 2) X` (with `2 ≤ X`), `stoppingPrefix X n ∈ stoppingSet X`. -/
lemma stoppingPrefix_mem_stoppingSet {X n : ℕ} (hX : 2 ≤ X) (hn : n ∈ Finset.Ioc (X / 2) X) :
    stoppingPrefix X n ∈ stoppingSet X := by
  rw [Finset.mem_Ioc] at hn
  have hn2 : 2 ≤ n := by
    have : 1 ≤ X / 2 := Nat.div_pos hX (by decide)
    omega
  have hmin2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hX_le : X ≤ n * n.minFac := by
    have hdiv : X ≤ 2 * (X / 2) + 1 := by omega
    have h2n : 2 * (X / 2 + 1) ≤ n * 2 := by omega
    have hmul : n * 2 ≤ n * n.minFac := Nat.mul_le_mul_left n hmin2
    omega
  rw [mem_stoppingSet_iff]
  refine ⟨two_le_stoppingPrefix X hn2, ?_, le_mul_minFac_stoppingPrefix X hn2 hX_le,
    stoppingPrefix_idem X n⟩
  exact (Nat.le_of_dvd (by omega) (stoppingPrefix_dvd X n)).trans hn.2

/-- Exact bijection identity decomposing `∑_{n ∈ Ioc (X / 2) X} F n` into stopping prefixes
`a ∈ stoppingSet X` and unconstrained integer intervals `m ∈ Ioc (X / (2 * a)) (X / a)`. -/
theorem sum_Ioc_half_eq_sum_stoppingSet {X : ℕ} (hX : 2 ≤ X) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc (X / 2) X, F n =
      ∑ a ∈ stoppingSet X, ∑ m ∈ Finset.Ioc (X / (2 * a)) (X / a), F (a * m) := by
  rw [← Finset.sum_sigma (stoppingSet X) (fun a => Finset.Ioc (X / (2 * a)) (X / a))
    (fun x => F (x.1 * x.2))]
  refine (Finset.sum_nbij' (fun p : (a : ℕ) × ℕ => p.1 * p.2)
    (fun n => ⟨stoppingPrefix X n, n / stoppingPrefix X n⟩) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_sigma, mem_stoppingSet_iff, Finset.mem_Ioc] at hp ⊢
    rcases hp with ⟨⟨ha2, _, _, _⟩, hm1, hm2⟩
    have ha_pos : 0 < p.1 := by omega
    have h1 : X / 2 < p.1 * p.2 := by
      rw [← Nat.div_div_eq_div_mul] at hm1
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul ha_pos).mp hm1
    have h2 : p.1 * p.2 ≤ X := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le ha_pos).mp hm2
    exact ⟨h1, h2⟩
  · intro n hn
    have ha_mem : stoppingPrefix X n ∈ stoppingSet X := stoppingPrefix_mem_stoppingSet hX hn
    rw [Finset.mem_sigma]
    refine ⟨ha_mem, ?_⟩
    rw [Finset.mem_Ioc] at hn ⊢
    have ha2 : 2 ≤ stoppingPrefix X n := (mem_stoppingSet_iff.mp ha_mem).1
    have ha_pos : 0 < stoppingPrefix X n := by omega
    have hmul : stoppingPrefix X n * (n / stoppingPrefix X n) = n :=
      Nat.mul_div_cancel' (stoppingPrefix_dvd X n)
    refine ⟨?_, ?_⟩
    · rw [← Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul ha_pos, Nat.mul_comm, hmul]
      exact hn.1
    · rw [Nat.le_div_iff_mul_le ha_pos, Nat.mul_comm, hmul]
      exact hn.2
  · intro p hp
    simp only [Finset.mem_sigma, mem_stoppingSet_iff, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨ha2, _, haX, ha_id⟩, hm1, hm2⟩
    have ha_pos : 0 < p.1 := by omega
    have hm_ge1 : 1 ≤ p.2 := Nat.zero_lt_of_lt hm1
    have hm_le_min : p.2 ≤ p.1.minFac := by
      calc
        p.2 ≤ X / p.1 := hm2
        _ ≤ (p.1 * p.1.minFac) / p.1 := Nat.div_le_div_right haX
        _ = p.1.minFac := Nat.mul_div_right p.1.minFac ha_pos
    have hstop : stoppingPrefix X (p.1 * p.2) = p.1 :=
      stoppingPrefix_mul_of_le_minFac X ha2 haX ha_id hm_ge1 hm_le_min
    ext
    · exact hstop
    · rw [hstop, Nat.mul_div_right p.2 ha_pos]
  · intro n _
    exact Nat.mul_div_cancel' (stoppingPrefix_dvd X n)
  · intro _ _
    rfl

/-- For every `a ∈ stoppingSet X` and `m ∈ Ioc (X / (2 * a)) (X / a)`, `P (a * m) = P a`. -/
theorem P_mul_eq_P_of_mem_stoppingSet {X a m : ℕ}
    (ha : a ∈ stoppingSet X) (hm : m ∈ Finset.Ioc (X / (2 * a)) (X / a)) :
    P (a * m) = P a := by
  rw [mem_stoppingSet_iff] at ha
  rw [Finset.mem_Ioc] at hm
  rcases ha with ⟨ha2, _, haX, ha_id⟩
  have ha_pos : 0 < a := by omega
  have hm1 : 1 ≤ m := Nat.zero_lt_of_lt hm.1
  have hm_le : m ≤ a.minFac := by
    calc
      m ≤ X / a := hm.2
      _ ≤ (a * a.minFac) / a := Nat.div_le_div_right haX
      _ = a.minFac := Nat.mul_div_right a.minFac ha_pos
  have ham2 : 2 ≤ a * m := by nlinarith
  have hstop : stoppingPrefix X (a * m) = a :=
    stoppingPrefix_mul_of_le_minFac X ha2 haX ha_id hm1 hm_le
  rw [← P_stoppingPrefix X ham2, hstop]

/-- The 6-line recursive decreasing prefix above threshold `Y`:
returns the first decreasing prefix `a = q₁ ⋯ qₜ` of `n` that exceeds `Y`. -/
def prefixAbove (Y : ℕ) (n : ℕ) : ℕ :=
  if _h : 2 ≤ n then
    let a' := prefixAbove Y (n / n.minFac)
    if Y < a' then a' else n
  else 1
termination_by n
decreasing_by exact div_minFac_lt _h

lemma prefixAbove_of_lt_two (Y : ℕ) {n : ℕ} (hn : n < 2) :
    prefixAbove Y n = 1 := by
  rw [prefixAbove, dif_neg (not_le_of_gt hn)]

lemma prefixAbove_of_two_le (Y : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    prefixAbove Y n =
      let a' := prefixAbove Y (n / n.minFac)
      if Y < a' then a' else n := by
  rw [prefixAbove, dif_pos hn]

/-- `prefixAbove Y n` always divides `n`. -/
theorem prefixAbove_dvd (Y : ℕ) : ∀ n : ℕ, prefixAbove Y n ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · rw [prefixAbove_of_lt_two Y hn]
      exact one_dvd n
    · rw [prefixAbove_of_two_le Y hn]
      dsimp only
      split_ifs
      · exact (ih (n / n.minFac) (div_minFac_lt hn)).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
      · exact dvd_rfl

/-- If `1 ≤ Y < n`, then `Y < prefixAbove Y n`. -/
theorem lt_prefixAbove {Y n : ℕ} (hY : 1 ≤ Y) (hYn : Y < n) :
    Y < prefixAbove Y n := by
  have hn2 : 2 ≤ n := by omega
  rw [prefixAbove_of_two_le Y hn2]
  dsimp only
  split_ifs with hlt
  · exact hlt
  · exact hYn

/-- For `1 ≤ Y`, `prefixAbove Y n / (prefixAbove Y n).minFac ≤ Y`. -/
theorem div_minFac_prefixAbove_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∀ n : ℕ, prefixAbove Y n / (prefixAbove Y n).minFac ≤ Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · rw [prefixAbove_of_lt_two Y hn]
      exact (Nat.div_le_self 1 _).trans hY
    · rw [prefixAbove_of_two_le Y hn]
      dsimp only
      split_ifs with hlt
      · exact ih (n / n.minFac) (div_minFac_lt hn)
      · by_contra hgt
        exact hlt (lt_prefixAbove hY (not_le.mp hgt))

/-- `prefixAbove Y n` preserves `P n` whenever `1 ≤ Y` and `2 ≤ n`. -/
theorem P_prefixAbove {Y : ℕ} (hY : 1 ≤ Y) :
    ∀ {n : ℕ}, 2 ≤ n → P (prefixAbove Y n) = P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [prefixAbove_of_two_le Y hn]
    dsimp only
    split_ifs with hlt
    · have hdiv2 : 2 ≤ n / n.minFac := by
        by_contra hlt2
        have h1 : prefixAbove Y (n / n.minFac) = 1 :=
          prefixAbove_of_lt_two Y (not_le.mp hlt2)
        omega
      rw [ih (n / n.minFac) (div_minFac_lt hn) hdiv2, P_div_minFac hn hdiv2]
    · rfl

/-- `prefixAbove Y` is idempotent: `prefixAbove Y (prefixAbove Y n) = prefixAbove Y n`. -/
theorem prefixAbove_idem (Y : ℕ) :
    ∀ n : ℕ, prefixAbove Y (prefixAbove Y n) = prefixAbove Y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · rw [prefixAbove_of_lt_two Y hn, prefixAbove_of_lt_two Y (by decide)]
    · rw [prefixAbove_of_two_le Y hn]
      dsimp only
      split_ifs with hlt
      · exact ih (n / n.minFac) (div_minFac_lt hn)
      · rw [prefixAbove_of_two_le Y hn]
        dsimp only
        rw [if_neg hlt]

/-- Inverse property for `prefixAbove Y`: if `2 ≤ a`, `Y < a`, and `prefixAbove Y a = a`,
then for every `m ≥ 1` with `P m ≤ a.minFac`, `prefixAbove Y (a * m) = a`. -/
theorem prefixAbove_mul_of_P_le_minFac (Y : ℕ) {a : ℕ}
    (ha2 : 2 ≤ a) (haY : Y < a) (ha_id : prefixAbove Y a = a) :
    ∀ m : ℕ, 1 ≤ m → P m ≤ a.minFac → prefixAbove Y (a * m) = a := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hPm
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · simpa using ha_id
    · have ham2 : 2 ≤ a * m := by nlinarith
      have hm_min : m.minFac ≤ a.minFac := (minFac_le_P hm2).trans hPm
      have hmin_mul : (a * m).minFac = m.minFac := by
        rw [minFac_mul ha2 hm2, min_eq_right hm_min]
      have hdiv_eq : (a * m) / (a * m).minFac = a * (m / m.minFac) := by
        rw [hmin_mul, Nat.mul_div_assoc a (Nat.minFac_dvd m)]
      have hm'_lt : m / m.minFac < m := div_minFac_lt hm2
      have hm'_ge1 : 1 ≤ m / m.minFac :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m))
          (Nat.minFac_prime (by omega)).pos
      have hm'_P : P (m / m.minFac) ≤ a.minFac :=
        (P_le_of_dvd (by omega) (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))).trans hPm
      have ha' : prefixAbove Y ((a * m) / (a * m).minFac) = a := by
        rw [hdiv_eq]
        exact ih (m / m.minFac) hm'_lt hm'_ge1 hm'_P
      rw [prefixAbove_of_two_le Y ham2]
      dsimp only
      rw [ha', if_pos haY]

/-- For every `1 ≤ Y` and `2 ≤ n`, the cofactor `n / prefixAbove Y n` has all prime factors
at most `(prefixAbove Y n).minFac`. -/
theorem P_div_prefixAbove_le_minFac {Y : ℕ} (hY : 1 ≤ Y) :
    ∀ {n : ℕ}, 2 ≤ n → P (n / prefixAbove Y n) ≤ (prefixAbove Y n).minFac := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [prefixAbove_of_two_le Y hn]
    dsimp only
    split_ifs with hlt
    · have hdiv2 : 2 ≤ n / n.minFac := by
        by_contra hlt2
        have h1 : prefixAbove Y (n / n.minFac) = 1 :=
          prefixAbove_of_lt_two Y (not_le.mp hlt2)
        omega
      set a' := prefixAbove Y (n / n.minFac)
      have ha'2 : 2 ≤ a' := by omega
      have hdvd' : a' ∣ n / n.minFac := prefixAbove_dvd Y (n / n.minFac)
      have hdvd_n : a' ∣ n := hdvd'.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
      have hmin_le : n.minFac ≤ a'.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
          ((Nat.minFac_dvd a').trans hdvd_n)
      have h_quot : n / a' = n.minFac * ((n / n.minFac) / a') := by
        have h1 : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
        conv_lhs => rw [h1]
        exact Nat.mul_div_assoc n.minFac hdvd'
      have hq_pos : (n / n.minFac) / a' ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd') (by omega)).ne'
      have hp_min : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hPmin : P n.minFac = n.minFac := Nat.Prime.maxPrimeFac_eq_self hp_min
      rw [h_quot, P_mul hp_min.ne_zero hq_pos, hPmin]
      exact max_le hmin_le (ih (n / n.minFac) (div_minFac_lt hn) hdiv2)
    · rw [Nat.div_self (by omega), P_one]
      exact (Nat.minFac_prime (by omega)).pos

/-- The set of prefixes `a ∈ Ioc Y X` produced by `prefixAbove Y`. -/
def prefixAboveSet (Y X : ℕ) : Finset ℕ :=
  (Finset.Ioc Y X).filter (fun a => prefixAbove Y a = a)

lemma mem_prefixAboveSet_iff {Y X a : ℕ} :
    a ∈ prefixAboveSet Y X ↔ Y < a ∧ a ≤ X ∧ prefixAbove Y a = a := by
  simp only [prefixAboveSet, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-- For `1 ≤ Y ≤ X / 2` and `n ∈ Ioc (X / 2) X`, `prefixAbove Y n ∈ prefixAboveSet Y X`. -/
lemma prefixAbove_mem_prefixAboveSet {Y X n : ℕ}
    (hY : 1 ≤ Y) (hYX : Y ≤ X / 2) (hn : n ∈ Finset.Ioc (X / 2) X) :
    prefixAbove Y n ∈ prefixAboveSet Y X := by
  rw [Finset.mem_Ioc] at hn
  have hYn : Y < n := lt_of_le_of_lt hYX hn.1
  have hn_pos : 0 < n := by omega
  rw [mem_prefixAboveSet_iff]
  refine ⟨lt_prefixAbove hY hYn, ?_, prefixAbove_idem Y n⟩
  exact (Nat.le_of_dvd hn_pos (prefixAbove_dvd Y n)).trans hn.2

/-- Exact bijection identity at ANY threshold `1 ≤ Y ≤ X / 2`:
decomposes `∑_{n ∈ Ioc (X / 2) X} F n` into prefixes `u ∈ prefixAboveSet Y X`
and `u.minFac`-smooth cofactors `m ∈ Ioc (X / (2 * u)) (X / u)`. -/
theorem sum_Ioc_half_eq_sum_prefixAboveSet {Y X : ℕ}
    (hY : 1 ≤ Y) (hYX : Y ≤ X / 2) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc (X / 2) X, F n =
      ∑ u ∈ prefixAboveSet Y X,
        ∑ m ∈ (Finset.Ioc (X / (2 * u)) (X / u)).filter (fun m => P m ≤ u.minFac),
          F (u * m) := by
  rw [← Finset.sum_sigma (prefixAboveSet Y X)
    (fun u => (Finset.Ioc (X / (2 * u)) (X / u)).filter (fun m => P m ≤ u.minFac))
    (fun x => F (x.1 * x.2))]
  refine (Finset.sum_nbij' (fun p : (u : ℕ) × ℕ => p.1 * p.2)
    (fun n => ⟨prefixAbove Y n, n / prefixAbove Y n⟩) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_sigma, mem_prefixAboveSet_iff, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rcases hp with ⟨⟨huY, _, _⟩, ⟨hm1, hm2⟩, _⟩
    have hu_pos : 0 < p.1 := by omega
    have h1 : X / 2 < p.1 * p.2 := by
      rw [← Nat.div_div_eq_div_mul] at hm1
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul hu_pos).mp hm1
    have h2 : p.1 * p.2 ≤ X := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hu_pos).mp hm2
    exact ⟨h1, h2⟩
  · intro n hn
    have hu_mem : prefixAbove Y n ∈ prefixAboveSet Y X :=
      prefixAbove_mem_prefixAboveSet hY hYX hn
    rw [Finset.mem_sigma]
    refine ⟨hu_mem, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ioc]
    rw [Finset.mem_Ioc] at hn
    have hn2 : 2 ≤ n := by omega
    have hu_pos : 0 < prefixAbove Y n := by
      have := (mem_prefixAboveSet_iff.mp hu_mem).1
      omega
    have hmul : prefixAbove Y n * (n / prefixAbove Y n) = n :=
      Nat.mul_div_cancel' (prefixAbove_dvd Y n)
    refine ⟨⟨?_, ?_⟩, P_div_prefixAbove_le_minFac hY hn2⟩
    · rw [← Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul hu_pos, Nat.mul_comm, hmul]
      exact hn.1
    · rw [Nat.le_div_iff_mul_le hu_pos, Nat.mul_comm, hmul]
      exact hn.2
  · intro p hp
    simp only [Finset.mem_sigma, mem_prefixAboveSet_iff, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨huY, _, hu_id⟩, ⟨hm1, _⟩, hPm⟩
    have hu2 : 2 ≤ p.1 := by omega
    have hu_pos : 0 < p.1 := by omega
    have hm_ge1 : 1 ≤ p.2 := Nat.zero_lt_of_lt hm1
    have hpref : prefixAbove Y (p.1 * p.2) = p.1 :=
      prefixAbove_mul_of_P_le_minFac Y hu2 huY hu_id p.2 hm_ge1 hPm
    ext
    · exact hpref
    · rw [hpref, Nat.mul_div_right p.2 hu_pos]
  · intro n _
    exact Nat.mul_div_cancel' (prefixAbove_dvd Y n)
  · intro _ _
    rfl

/-- For every `u ∈ prefixAboveSet Y X` (with `1 ≤ Y`) and `m ≥ 1` with `P m ≤ u.minFac`,
`P (u * m) = P u`. -/
theorem P_mul_eq_P_of_mem_prefixAboveSet {Y X u m : ℕ}
    (hY : 1 ≤ Y) (hu : u ∈ prefixAboveSet Y X) (hm1 : 1 ≤ m) (hPm : P m ≤ u.minFac) :
    P (u * m) = P u := by
  rw [mem_prefixAboveSet_iff] at hu
  rcases hu with ⟨huY, _, hu_id⟩
  have hu2 : 2 ≤ u := by omega
  have hum2 : 2 ≤ u * m := by nlinarith
  have hpref : prefixAbove Y (u * m) = u :=
    prefixAbove_mul_of_P_le_minFac Y hu2 huY hu_id m hm1 hPm
  rw [← P_prefixAbove hY hum2, hpref]

/-- At `Y = 1`, `prefixAbove 1 n = P n` for all `n ≥ 1`. -/
theorem prefixAbove_one_eq_P : ∀ {n : ℕ}, 1 ≤ n → prefixAbove 1 n = P n := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [prefixAbove_of_lt_two 1 (by decide), P_one]
  · set u := prefixAbove 1 n
    have hu_P : P u = P n := P_prefixAbove (le_refl 1) hn2
    have hu_gt : 1 < u := lt_prefixAbove (le_refl 1) hn2
    have hu_div : u / u.minFac ≤ 1 := div_minFac_prefixAbove_le (le_refl 1) n
    have hu_prime : u.Prime := by
      have hmul : u.minFac * (u / u.minFac) = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
      have hpos : 1 ≤ u / u.minFac :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd u))
          (Nat.minFac_prime (by omega)).pos
      have heq1 : u / u.minFac = 1 := le_antisymm hu_div hpos
      rw [heq1, mul_one] at hmul
      rw [← hmul]
      exact Nat.minFac_prime (by omega)
    have hPu : P u = u := Nat.Prime.maxPrimeFac_eq_self hu_prime
    rw [← hu_P, hPu]

end Erdos371
