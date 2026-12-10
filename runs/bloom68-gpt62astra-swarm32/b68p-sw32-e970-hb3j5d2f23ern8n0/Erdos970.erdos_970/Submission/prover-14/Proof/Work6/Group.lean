import FormalConjecturesUtil

/-! # Iterating a local sieve step over square shells of primes -/

namespace LocalBrun6

open Finset

/-- Each integer up to `u²` has at most two prime divisors in the shell.
Counting multiples of those primes bounds their reciprocal mass. -/
private lemma squareShell_mass (B : Finset ℕ) (u : ℕ) (hu : 2 ≤ u)
    (hprime : ∀ p ∈ B, p.Prime) (hl : ∀ p ∈ B, u ≤ p) (hr : ∀ p ∈ B, p ≤ u^2) :
    (∑ p ∈ B, (p : ℝ)⁻¹) ≤ 4 := by
  let N := u ^ 2
  have hN : 0 < N := pow_pos (by omega : 0 < u) 2
  -- Three distinct prime divisors from B would have product at least u³ > N.
  have cap (t : ℕ) (ht : t ∈ Finset.Ioc 0 N) :
      (B.filter (fun p => p ∣ t)).card ≤ 2 := by
    by_contra! h
    obtain ⟨p, q, r, hp, hq, hr', hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp h
    obtain ⟨hp, hpt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr', hrt⟩ := Finset.mem_filter.mp hr'
    have hc : (p * q).Coprime r := Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes (hprime p hp) (hprime r hr')).mpr hpr,
       (Nat.coprime_primes (hprime q hq) (hprime r hr')).mpr hqr⟩
    have hd : p * q * r ∣ t := hc.mul_dvd_of_dvd_of_dvd
      (Nat.Prime.dvd_mul_of_dvd_ne hpq (hprime p hp) (hprime q hq) hpt hqt) hrt
    have hlo : u * u * u ≤ p * q * r :=
      Nat.mul_le_mul (Nat.mul_le_mul (hl p hp) (hl q hq)) (hl r hr')
    have hhi : p * q * r ≤ N :=
      (Nat.le_of_dvd (Finset.mem_Ioc.mp ht).1 hd).trans (Finset.mem_Ioc.mp ht).2
    have hlt : N < N * u := by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < u) hN
    exact hlt.not_ge (by simpa only [N, pow_two] using hlo.trans hhi)
  -- Count pairs (p,t) with p ∣ t by either coordinate.
  have count : (∑ p ∈ B, N / p) ≤ N * 2 := calc
    _ = ∑ p ∈ B, ((Finset.Ioc 0 N).filter (fun t => p ∣ t)).card := by
      simp only [Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ t ∈ Finset.Ioc 0 N, (B.filter (fun p => p ∣ t)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p t : ℕ => p ∣ t)
    _ ≤ ∑ _t ∈ Finset.Ioc 0 N, 2 := Finset.sum_le_sum cap
    _ = _ := by simp
  have countR : (∑ p ∈ B, ((N / p : ℕ) : ℝ)) ≤ (N : ℝ) * 2 := by exact_mod_cast count
  apply (mul_le_mul_iff_right₀ (show 0 < (N : ℝ) by exact_mod_cast hN)).mp
  calc
    (N : ℝ) * (∑ p ∈ B, (p : ℝ)⁻¹) = ∑ p ∈ B, (N : ℝ) * (p : ℝ)⁻¹ :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ B, 2 * ((N / p : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpos := (hprime p hp).pos
      have hdiv : 1 ≤ N / p := (Nat.one_le_div_iff hpos).mpr (hr p hp)
      have hfloor : N ≤ 2 * (N / p) * p := calc
        N ≤ p * (N / p + 1) := (Nat.lt_mul_div_succ N hpos).le
        _ ≤ p * (2 * (N / p)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.mul_comm _ _
      rw [← div_eq_mul_inv, div_le_iff₀ (show 0 < (p : ℝ) by exact_mod_cast hpos)]
      exact_mod_cast hfloor
    _ = 2 * (∑ p ∈ B, ((N / p : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ((N : ℝ) * 2) := mul_le_mul_of_nonneg_left countR (by norm_num)
    _ = (N : ℝ) * 4 := by ring

/-- The shell cutoffs are `2, 4, 16, 256, …`. -/
private def cutoff (l : ℕ) : ℕ := 2 ^ (2 ^ l)

private lemma cutoff_zero : cutoff 0 = 2 := rfl

private lemma cutoff_succ (l : ℕ) : cutoff (l + 1) = (cutoff l) ^ 2 := by
  unfold cutoff
  rw [pow_succ (2 : ℕ) l, pow_mul]

private lemma two_le_cutoff (l : ℕ) : 2 ≤ cutoff l := by
  unfold cutoff
  exact Nat.one_lt_two_pow (by positivity)

/-- The first cutoff strictly above `z` covers all of `S` with bounded overshoot. -/
private lemma exists_cutoff (z : ℕ) : ∃ L, z < cutoff L ∧ cutoff L ≤ 4 * (z + 2) ^ 2 := by
  have h : ∃ l, z < cutoff l := ⟨z, z.lt_two_pow_self.trans (2 ^ z).lt_two_pow_self⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases e : Nat.find h with
  | zero =>
    rw [cutoff_zero]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (z + 2)
    omega
  | succ l =>
    have hlt : l < Nat.find h := by omega
    have hl : cutoff l ≤ z := le_of_not_gt (Nat.find_min h hlt)
    rw [cutoff_succ]
    calc
      cutoff l ^ 2 ≤ (z + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := by omega

/-- The truncated arithmetic–geometric sum, with the exact discarded tail. -/
private lemma weighted_shell_sum (L : ℕ) :
    (∑ j ∈ range L, 2 ^ (L - j) * (j + 3)) + 2 * (L + 4) = 8 * 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hshift : (∑ j ∈ range L, 2 ^ (L + 1 - j) * (j + 3)) =
        2 * ∑ j ∈ range L, 2 ^ (L - j) * (j + 3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show L + 1 - j = (L - j) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, hshift, show L + 1 - L = 1 by omega, pow_succ (2 : ℕ) L]
    omega

/-- The log of each cost is proportional to `2^(L-j) * (j+3)`. -/
private lemma cutoff_product (L a : ℕ) :
    (∏ j ∈ range L, cutoff (L - j) ^ (a * (j + 3))) ≤ cutoff L ^ (8 * a) := by
  have hsum := weighted_shell_sum L
  calc
    _ = ∏ j ∈ range L, 2 ^ ((2 ^ (L - j) * (j + 3)) * a) := by
      apply prod_congr rfl
      intro j _
      simp only [cutoff, ← pow_mul]
      congr 1
      ac_rfl
    _ = 2 ^ ((∑ j ∈ range L, 2 ^ (L - j) * (j + 3)) * a) := by
      rw [prod_pow_eq_pow_sum, sum_mul]
    _ ≤ 2 ^ ((8 * 2 ^ L) * a) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a (by omega))
    _ = cutoff L ^ (8 * a) := by
      simp only [cutoff, ← pow_mul]
      congr 1
      ac_rfl

/-- Iterate a block step from the empty prime set to `S`, spending at most a
polynomial in the largest permitted prime, uniformly in the number of shells. -/
lemma groupBound (A : Finset ℕ → ℕ → ℕ → Prop) (S : Finset ℕ) (g : ℕ → ℝ) (z : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hz : ∀ p ∈ S, p ≤ z) (hgdim : ∀ p ∈ S, g p ≤ 4 / (p : ℝ))
    (base : ∀ j, A ∅ j 1)
    (step : ∀ (P B : Finset ℕ) (j D K : ℕ), P ⊆ S → B ⊆ S → Disjoint P B →
      (∑ p ∈ B, g p) ≤ 16 → (∀ p ∈ B, p ≤ K) → 1 ≤ K → A P (j + 1) D →
      A (P ∪ B) j (D * K ^ (400 * (j + 3)))) :
    ∃ D, D ≤ (4 * (z + 2) ^ 2) ^ 7000 ∧ A S 0 D := by
  obtain ⟨L, hzL, hLz⟩ := exists_cutoff z
  let c (i : ℕ) := cutoff (L - i)
  let P (i : ℕ) := S.filter fun p => p < c i
  let f (i : ℕ) := c i ^ (400 * (i + 3))
  -- At index i, the costs for the smaller primes (indices in [i,L)) are already paid.
  let Q (i : ℕ) := A (P i) i (∏ t ∈ Ico i L, f t)
  have start : Q L := by
    have hempty : P L = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hpS, hlt⟩ := mem_filter.mp h
      exact (hp p hpS).two_le.not_gt (by simpa only [c, Nat.sub_self, cutoff_zero] using hlt)
    simpa only [Q, hempty, Ico_self, prod_empty] using base L
  have nextShell (i : ℕ) (hi : i < L) (ih : Q (i + 1)) : Q i := by
    let B := S.filter fun p => c (i + 1) ≤ p ∧ p < c i
    have hB (p : ℕ) (h : p ∈ B) : p ∈ S ∧ c (i + 1) ≤ p ∧ p < c i := mem_filter.mp h
    have hcut : c i = c (i + 1) ^ 2 := by
      change cutoff (L - i) = cutoff (L - (i + 1)) ^ 2
      rw [← cutoff_succ, show L - i = L - (i + 1) + 1 by omega]
    have hmono : c (i + 1) ≤ c i := hcut ▸ Nat.le_self_pow (by decide : 2 ≠ 0) _
    have hunion : P (i + 1) ∪ B = P i := by
      ext p
      by_cases h : p ∈ S <;> simp [P, B, h]
      omega
    have hdis : Disjoint (P (i + 1)) B := disjoint_left.mpr fun p h h' =>
      (hB p h').2.1.not_gt (mem_filter.mp h).2
    have hm := squareShell_mass B (c (i + 1)) (two_le_cutoff _) (fun p h => hp p (hB p h).1)
      (fun p h => (hB p h).2.1) (fun p h => (hB p h).2.2.le.trans_eq hcut)
    have hgB : (∑ p ∈ B, g p) ≤ 16 := calc
      _ ≤ ∑ p ∈ B, 4 / (p : ℝ) := sum_le_sum fun p h => hgdim p (hB p h).1
      _ = 4 * ∑ p ∈ B, (p : ℝ)⁻¹ := by simp only [div_eq_mul_inv, mul_sum]
      _ ≤ 16 := by linarith
    dsimp only [Q]
    rw [prod_eq_prod_Ico_succ_bot hi f, mul_comm, ← hunion]
    exact step _ B i _ (c i) (filter_subset _ _) (filter_subset _ _) hdis hgB
      (fun p h => (hB p h).2.2.le) (le_trans (by decide : 1 ≤ 2) (two_le_cutoff _)) ih
  have h0 : Q 0 := Nat.decreasingInduction' (P := Q)
    (fun i hi _ ih => nextShell i hi ih) (Nat.zero_le L) start
  have hfull : P 0 = S := by
    apply filter_eq_self.mpr
    intro p h
    simpa only [c, Nat.sub_zero] using lt_of_le_of_lt (hz p h) hzL
  refine ⟨∏ i ∈ range L, f i, ?_, ?_⟩
  · exact (cutoff_product L 400).trans (pow_le_pow hLz
      (one_le_two.trans ((two_le_cutoff L).trans hLz)) (by decide : 8 * 400 ≤ 7000))
  · simpa only [Q, hfull, Nat.Ico_zero_eq_range] using h0

end LocalBrun6
