import FormalConjecturesUtil

/-!
# Basic Iterated Primorial Pigeonhole Bound for Erdős Problem 970

This module proves an explicit finite upper bound `jacobsthalTower k (k + 1)` on Jacobsthal's
function `h(k)` for every `k : ℕ`, reducing `erdos_970` to sufficiently large `k ≥ K₀`.
-/

namespace Erdos970

open scoped BigOperators

/-- Product of all primes in `1..m`. -/
def primorialUpTo (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, p

lemma primorialUpTo_pos (m : ℕ) : 0 < primorialUpTo m := by
  unfold primorialUpTo
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

lemma dvd_primorialUpTo {p m : ℕ} (hp : p.Prime) (hpm : p ≤ m) :
    p ∣ primorialUpTo m := by
  unfold primorialUpTo
  apply Finset.dvd_prod_of_mem
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hp.pos, hpm⟩, hp⟩

/-- Step function for the iterated primorial tower. -/
def towerNext (k M : ℕ) : ℕ :=
  (k + 1) * (M + 2) * primorialUpTo M

/-- Iterated primorial tower `jacobsthalTower k j`. -/
def jacobsthalTower (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => towerNext k (jacobsthalTower k j)

lemma towerNext_gt (k M : ℕ) : M < towerNext k M := by
  unfold towerNext
  have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have h2 : 1 ≤ primorialUpTo M := primorialUpTo_pos M
  have h3 : M + 2 ≤ (k + 1) * (M + 2) * 1 := by nlinarith
  have h4 : (k + 1) * (M + 2) * 1 ≤ (k + 1) * (M + 2) * primorialUpTo M :=
    Nat.mul_le_mul_left _ h2
  omega

lemma jacobsthalTower_strictMono (k : ℕ) : StrictMono (jacobsthalTower k) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  simpa [jacobsthalTower] using towerNext_gt k (jacobsthalTower k j)

lemma jacobsthalTower_pos (k j : ℕ) : 0 < jacobsthalTower k j := by
  induction j with
  | zero => simp [jacobsthalTower]
  | succ j ih =>
    simp only [jacobsthalTower]
    have := towerNext_gt k (jacobsthalTower k j)
    omega

/-- Slice of prime factors of `n` in `(jacobsthalTower k j, jacobsthalTower k (j + 1)]`. -/
def towerSlice (k n j : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => jacobsthalTower k j < p ∧ p ≤ jacobsthalTower k (j + 1))

lemma disjoint_towerSlice (k n : ℕ) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (towerSlice k n j₁) (towerSlice k n j₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [towerSlice, Finset.mem_filter] at hp₁ hp₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : jacobsthalTower k (j₁ + 1) ≤ jacobsthalTower k j₂ :=
      (jacobsthalTower_strictMono k).monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : jacobsthalTower k (j₂ + 1) ≤ jacobsthalTower k j₁ :=
      (jacobsthalTower_strictMono k).monotone (Nat.succ_le_of_lt hgt)
    omega

lemma exists_empty_towerSlice {k n : ℕ} (hk : n.primeFactors.card ≤ k) :
    ∃ j ∈ Finset.range (k + 1), towerSlice k n j = ∅ := by
  by_contra! hne
  have h1 : ∀ j ∈ Finset.range (k + 1), 1 ≤ (towerSlice k n j).card := by
    intro j hj
    exact Finset.card_pos.mpr (hne j hj)
  have hsum : k + 1 ≤ ∑ j ∈ Finset.range (k + 1), (towerSlice k n j).card := by
    calc k + 1 = ∑ _j ∈ Finset.range (k + 1), 1 := by simp
      _ ≤ ∑ j ∈ Finset.range (k + 1), (towerSlice k n j).card := Finset.sum_le_sum h1
  have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (towerSlice k n) := by
    intro j₁ _ j₂ _ hne'
    exact disjoint_towerSlice k n hne'
  have hbi : (Finset.biUnion (Finset.range (k + 1)) (towerSlice k n)).card =
      ∑ j ∈ Finset.range (k + 1), (towerSlice k n j).card :=
    Finset.card_biUnion hdisj
  have hsub : Finset.biUnion (Finset.range (k + 1)) (towerSlice k n) ⊆ n.primeFactors := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨j, _, hj⟩
    exact (Finset.mem_filter.mp hj).1
  have hcard : (Finset.biUnion (Finset.range (k + 1)) (towerSlice k n)).card ≤ n.primeFactors.card :=
    Finset.card_le_card hsub
  omega

/-- Given any gap `(M, L]` free of prime factors of `n` where `L = towerNext k M`,
every interval of length `L` contains an integer coprime to `n`. -/
lemma exists_coprime_of_empty_slice {k n M : ℕ} (hn : 0 < n) (hk : n.primeFactors.card ≤ k)
    (hgap : ∀ p ∈ n.primeFactors, p ≤ M ∨ towerNext k M < p) (a : ℤ) :
    ∃ i : ℕ, i < towerNext k M ∧ (a + i).natAbs.Coprime n := by
  set W : ℕ := (M + 2) * primorialUpTo M
  have hW_pos : 0 < W := Nat.mul_pos (by omega) (primorialUpTo_pos M)
  have hL_eq : towerNext k M = (k + 1) * W := by
    simp only [towerNext, W, mul_assoc]
  set b : ℤ := (1 - a) % (W : ℤ)
  have hb_nonneg : 0 ≤ b := Int.emod_nonneg (1 - a) (by exact_mod_cast hW_pos.ne')
  have hb_lt : b < (W : ℤ) := Int.emod_lt_of_pos (1 - a) (by exact_mod_cast hW_pos)
  set b₀ : ℕ := b.toNat
  have hb₀_eq : (b₀ : ℤ) = b := Int.toNat_of_nonneg hb_nonneg
  have hb₀_lt : b₀ < W := by zify; linarith
  set idx : ℕ → ℕ := fun r => r * W + b₀
  have hidx_lt : ∀ r < k + 1, idx r < towerNext k M := by
    intro r hr
    rw [hL_eq]
    dsimp only [idx]
    have h1 : r * W + b₀ < r * W + W := Nat.add_lt_add_left hb₀_lt (r * W)
    have h2 : r * W + W ≤ (k + 1) * W := by
      have : r + 1 ≤ k + 1 := Nat.succ_le_of_lt hr
      nlinarith
    omega
  have hidx_mod : ∀ r : ℕ, (W : ℤ) ∣ (a + (idx r : ℤ)) - 1 := by
    intro r
    have hdiv : (W : ℤ) * ((1 - a) / (W : ℤ)) + b = 1 - a := Int.mul_ediv_add_emod (1 - a) (W : ℤ)
    refine ⟨(r : ℤ) - (1 - a) / (W : ℤ), ?_⟩
    push_cast [idx, hb₀_eq]
    linarith
  -- For any prime p | gcd((a + idx r).natAbs, n), we must have p > towerNext k M
  have hprime_gt : ∀ r : ℕ, ∀ p : ℕ, p.Prime → p ∣ (a + (idx r : ℤ)).natAbs → p ∣ n →
      towerNext k M < p := by
    intro r p hp hpa hpn
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
    rcases hgap p hpmem with hle | hgt
    · exfalso
      have hp_prim : p ∣ primorialUpTo M := dvd_primorialUpTo hp hle
      have hpW : (p : ℤ) ∣ (W : ℤ) := by
        exact_mod_cast dvd_mul_of_dvd_right hp_prim (M + 2)
      have hp_sub : (p : ℤ) ∣ (a + (idx r : ℤ)) - 1 := dvd_trans hpW (hidx_mod r)
      have hp_val : (p : ℤ) ∣ (a + (idx r : ℤ)) := Int.natCast_dvd.mpr hpa
      have hp_one : (p : ℤ) ∣ 1 := by
        have := dvd_sub hp_val hp_sub
        simpa using this
      have hp_one_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hp_one
      exact Nat.Prime.not_dvd_one hp hp_one_nat
    · exact hgt
  -- Each prime p ∈ n.primeFactors divides (a + idx r).natAbs for at most one r < k + 1
  set badR : ℕ → Finset ℕ := fun p =>
    (Finset.range (k + 1)).filter (fun r => p ∣ (a + (idx r : ℤ)).natAbs)
  have hbadR_card : ∀ p ∈ n.primeFactors, (badR p).card ≤ 1 := by
    intro p hpmem
    have hp : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
    have hpn : p ∣ n := (Nat.mem_primeFactors.mp hpmem).2.1
    have hnot_lt : ∀ r₁ r₂ : ℕ, r₁ ∈ badR p → r₂ ∈ badR p → ¬(r₁ < r₂) := by
      intro r₁ r₂ hr₁ hr₂ hlt
      simp only [badR, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have hp_gt : towerNext k M < p := hprime_gt r₁ p hp hr₁.2 hpn
      have hp₁ : (p : ℤ) ∣ a + (idx r₁ : ℤ) := Int.natCast_dvd.mpr hr₁.2
      have hp₂ : (p : ℤ) ∣ a + (idx r₂ : ℤ) := Int.natCast_dvd.mpr hr₂.2
      have hdiff : (p : ℤ) ∣ (a + (idx r₂ : ℤ)) - (a + (idx r₁ : ℤ)) := dvd_sub hp₂ hp₁
      have hdiff_eq : (a + (idx r₂ : ℤ)) - (a + (idx r₁ : ℤ)) = (((r₂ - r₁) * W : ℕ) : ℤ) := by
        simp only [idx]
        push_cast [Nat.cast_sub (le_of_lt hlt)]
        ring
      rw [hdiff_eq] at hdiff
      have hp_dvd_nat : p ∣ (r₂ - r₁) * W := Int.natCast_dvd_natCast.mp hdiff
      have hpos_diff : 0 < (r₂ - r₁) * W := Nat.mul_pos (Nat.sub_pos_of_lt hlt) hW_pos
      have hle_diff : p ≤ (r₂ - r₁) * W := Nat.le_of_dvd hpos_diff hp_dvd_nat
      have hlt_L : (r₂ - r₁) * W < towerNext k M := by
        rw [hL_eq]
        have : r₂ - r₁ < k + 1 := by omega
        exact Nat.mul_lt_mul_of_pos_right this hW_pos
      omega
    rw [Finset.card_le_one_iff]
    intro r₁ r₂ hr₁ hr₂
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact False.elim (hnot_lt r₁ r₂ hr₁ hr₂ hlt)
    · rfl
    · exact False.elim (hnot_lt r₂ r₁ hr₂ hr₁ hgt)
  -- Union of badR p over p ∈ n.primeFactors has cardinality ≤ k < k + 1
  have hunion_card : (Finset.biUnion n.primeFactors badR).card < (Finset.range (k + 1)).card := by
    calc (Finset.biUnion n.primeFactors badR).card
        ≤ ∑ p ∈ n.primeFactors, (badR p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ n.primeFactors, 1 := Finset.sum_le_sum hbadR_card
      _ = n.primeFactors.card := by simp
      _ ≤ k := hk
      _ < k + 1 := Nat.lt_succ_self k
      _ = (Finset.range (k + 1)).card := by simp
  have hexists : ∃ r ∈ Finset.range (k + 1), r ∉ Finset.biUnion n.primeFactors badR := by
    by_contra! hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨r, hr_mem, hr_not_bad⟩ := hexists
  have hr_lt : r < k + 1 := Finset.mem_range.mp hr_mem
  refine ⟨idx r, hidx_lt r hr_lt, ?_⟩
  rw [Nat.Coprime]
  by_contra hncop
  obtain ⟨p, hp, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hncop
  have hpa : p ∣ (a + (idx r : ℤ)).natAbs := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ n := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _)
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  apply hr_not_bad
  rw [Finset.mem_biUnion]
  exact ⟨p, hpmem, Finset.mem_filter.mpr ⟨hr_mem, hpa⟩⟩

/-- Unconditional iterated-primorial pigeonhole bound for Jacobsthal's function. -/
theorem jacobsthalTower_bound (k : ℕ) :
    ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < jacobsthalTower k (k + 1) ∧ (a + i).natAbs.Coprime n := by
  intro n hn hk a
  obtain ⟨j, hj_mem, hj_empty⟩ := exists_empty_towerSlice hk
  have hj_lt : j < k + 1 := Finset.mem_range.mp hj_mem
  have hgap : ∀ p ∈ n.primeFactors, p ≤ jacobsthalTower k j ∨ towerNext k (jacobsthalTower k j) < p := by
    intro p hp
    by_contra! hcontra
    have hmem : p ∈ towerSlice k n j := by
      rw [towerSlice, Finset.mem_filter]
      exact ⟨hp, hcontra.1, hcontra.2⟩
    rw [hj_empty] at hmem
    simp at hmem
  obtain ⟨i, hi_lt, hcop⟩ := exists_coprime_of_empty_slice hn hk hgap a
  have hmono : towerNext k (jacobsthalTower k j) ≤ jacobsthalTower k (k + 1) := by
    change jacobsthalTower k (j + 1) ≤ jacobsthalTower k (k + 1)
    exact (jacobsthalTower_strictMono k).monotone (Nat.succ_le_of_lt hj_lt)
  exact ⟨i, lt_of_lt_of_le hi_lt hmono, hcop⟩

/-- Reduction of the quadratic Jacobsthal bound to `k ≥ K₀`: if `C₀ * k ^ 2` is a valid bound
for all `k ≥ K₀`, then some explicit `C * k ^ 2` (`C > 0`) is a valid bound for all `k > 0`. -/
theorem exists_quad_bound_of_large_k (K₀ C₀ : ℕ)
    (hlarge : ∀ k : ℕ, K₀ ≤ k → ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < C₀ * k ^ 2 ∧ (a + i).natAbs.Coprime n) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∃ m : ℕ, m ≤ C * k ^ 2 ∧ ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
        ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n := by
  set C : ℕ := C₀ + (∑ j ∈ Finset.range K₀, jacobsthalTower j (j + 1)) + 1
  refine ⟨C, by omega, fun k hk => ?_⟩
  by_cases hge : K₀ ≤ k
  · refine ⟨C₀ * k ^ 2, ?_, hlarge k hge⟩
    have : C₀ ≤ C := by omega
    exact Nat.mul_le_mul_right (k ^ 2) this
  · have hlt : k < K₀ := Nat.lt_of_not_le hge
    refine ⟨jacobsthalTower k (k + 1), ?_, jacobsthalTower_bound k⟩
    have hmem : k ∈ Finset.range K₀ := Finset.mem_range.mpr hlt
    have hle_sum : jacobsthalTower k (k + 1) ≤ ∑ j ∈ Finset.range K₀, jacobsthalTower j (j + 1) :=
      Finset.single_le_sum (f := fun j => jacobsthalTower j (j + 1)) (fun j _ => Nat.zero_le _) hmem
    have hle_C : jacobsthalTower k (k + 1) ≤ C := by omega
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    calc jacobsthalTower k (k + 1) ≤ C * 1 := by omega
      _ ≤ C * k ^ 2 := Nat.mul_le_mul_left C hk2

end Erdos970
