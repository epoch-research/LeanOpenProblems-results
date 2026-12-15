import FormalConjecturesUtil

/-!
# Foundational Reductions for Erdős Problem 647

This module establishes the foundational reductions for disproving `Erdos647.erdos_647`:
1. Reduction from `⨆ m : Fin n, m + σ 0 m ≤ n + 2` to explicit witnesses `m < n`.
2. The Universal Small-Modulus Remainder Theorem (`small_modulus_witness`).
3. The 5-stage Remainder Bootstrap forcing `360360 ∣ n` for all putative counterexamples `n > 97656`,
   and ruling out all `24 < n ≤ 97656`.
-/

namespace Erdos647

open Filter ArithmeticFunction.sigma

lemma sigma_zero_eq_card_divisors (m : ℕ) : (σ 0) m = (Nat.divisors m).card := by
  simp [ArithmeticFunction.sigma_apply]

lemma not_iSup_le_of_witness {n m : ℕ} (hm : m < n) (hw : n + 3 ≤ m + (σ 0) m) :
    ¬ (⨆ i : Fin n, (i : ℕ) + (σ 0) (i : ℕ) ≤ n + 2) := by
  intro hle
  have hbdd : BddAbove (Set.range (fun i : Fin n => (i : ℕ) + (σ 0) (i : ℕ))) :=
    (Set.toFinite _).bddAbove
  have hm_le : m + (σ 0) m ≤ ⨆ i : Fin n, (i : ℕ) + (σ 0) (i : ℕ) :=
    le_ciSup hbdd ⟨m, hm⟩
  omega

/-- If `L > 0` divides `m` and `L * L < m`, then `m` has at least `2 * (Nat.divisors L).card`
divisors. -/
lemma two_mul_card_divisors_le {L m : ℕ} (hL : 0 < L) (hdvd : L ∣ m) (hsq : L * L < m) :
    2 * (Nat.divisors L).card ≤ (Nat.divisors m).card := by
  have hm_pos : 0 < m := by nlinarith
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm_pos
  let S₁ := Nat.divisors L
  let S₂ := S₁.image (fun d => m / d)
  have hsub₁ : S₁ ⊆ Nat.divisors m := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨ dvd_trans hd.1 hdvd, hm_ne ⟩
  have hsub₂ : S₂ ⊆ Nat.divisors m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.div_dvd_of_dvd (dvd_trans hd.1 hdvd), hm_ne⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₂ with ⟨d, hd, rfl⟩
    have hx_le : m / d ≤ L := Nat.le_of_dvd hL (Nat.mem_divisors.mp hx₁).1
    have hd_dvd_m : d ∣ m := dvd_trans (Nat.mem_divisors.mp hd).1 hdvd
    have hd_le : d ≤ L := Nat.le_of_dvd hL (Nat.mem_divisors.mp hd).1
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
    have : m ≤ L * L := by
      calc m = d * (m / d) := hmul.symm
        _ ≤ L * L := Nat.mul_le_mul hd_le hx_le
    omega
  have hinj : Set.InjOn (fun d => m / d) S₁ := by
    intro d₁ hd₁ d₂ hd₂ hdiv
    have hd₁_m : d₁ ∣ m := dvd_trans (Nat.mem_divisors.mp hd₁).1 hdvd
    have hd₂_m : d₂ ∣ m := dvd_trans (Nat.mem_divisors.mp hd₂).1 hdvd
    have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁_m
    have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂_m
    have hq_pos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm_pos hd₁_m)
      (Nat.pos_of_mem_divisors hd₁)
    nlinarith
  have hcard₂ : S₂.card = S₁.card := Finset.card_image_of_injOn hinj
  have hunion : S₁ ∪ S₂ ⊆ Nat.divisors m := Finset.union_subset hsub₁ hsub₂
  have hcard_union : (S₁ ∪ S₂).card ≤ (Nat.divisors m).card := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hcard₂] at hcard_union
  dsimp [S₁] at hcard_union
  omega


/-- **Universal Composite Cofactor Lemma**:
If `1 < M` and `¬ M.Prime`, then `3 ≤ (Nat.divisors M).card`. -/
lemma three_le_card_divisors_of_not_prime {M : ℕ} (hM : 1 < M) (hnp : ¬ M.Prime) :
    3 ≤ (Nat.divisors M).card := by
  let p := M.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ M := M.minFac_dvd
  have hsq_le : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnp
  have hp1 : 1 < p := hp.one_lt
  have hpM : p < M := by nlinarith [sq p]
  have hsub : ({1, p, M} : Finset ℕ) ⊆ M.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | rfl | rfl
    · exact ⟨one_dvd M, by omega⟩
    · exact ⟨hdvd, by omega⟩
    · exact ⟨dvd_refl x, by omega⟩
  have hcard : ({1, p, M} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  linarith [Finset.card_le_card hsub]

/-- **No-Square Composite Cofactor Lemma**:
If `1 < M`, `¬ M.Prime`, and `M % 3 = 2 ∨ M % 4 = 3`, then `4 ≤ (Nat.divisors M).card`. -/
lemma four_le_card_divisors_of_not_prime {M : ℕ} (hM : 1 < M) (hnp : ¬ M.Prime)
    (hmod : M % 3 = 2 ∨ M % 4 = 3) :
    4 ≤ (Nat.divisors M).card := by
  let p := M.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ M := M.minFac_dvd
  have hsq_le : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnp
  have hsq_ne : p * p ≠ M := by
    intro heq
    rcases hmod with h3 | h4
    · have h := congr_arg (· % 3) heq
      rw [Nat.mul_mod] at h
      have : p % 3 < 3 := Nat.mod_lt p (by decide)
      interval_cases p % 3 <;> omega
    · have h := congr_arg (· % 4) heq
      rw [Nat.mul_mod] at h
      have : p % 4 < 4 := Nat.mod_lt p (by decide)
      interval_cases p % 4 <;> omega
  have hsq_lt : p * p < M := by
    have : p * p ≤ M := by nlinarith [sq p]
    omega
  have hcard_p : (Nat.divisors p).card = 2 := by
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  have h2 := two_mul_card_divisors_le hp.pos hdvd hsq_lt
  omega

/-- **Mod-7 Quadratic Non-Residue Composite Cofactor Lemma**:
If `1 < M`, `¬ M.Prime`, and `M % 7 = 3 ∨ M % 7 = 5 ∨ M % 7 = 6`, then `4 ≤ (Nat.divisors M).card`. -/
lemma four_le_card_divisors_of_not_prime_mod_seven {M : ℕ} (hM : 1 < M) (hnp : ¬ M.Prime)
    (hmod : M % 7 = 3 ∨ M % 7 = 5 ∨ M % 7 = 6) :
    4 ≤ (Nat.divisors M).card := by
  let p := M.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ M := M.minFac_dvd
  have hsq_le : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnp
  have hsq_ne : p * p ≠ M := by
    intro heq
    have h := congr_arg (· % 7) heq
    rw [Nat.mul_mod] at h
    have : p % 7 < 7 := Nat.mod_lt p (by decide)
    rcases hmod with h7 | h7 | h7 <;> (interval_cases p % 7 <;> omega)
  have hsq_lt : p * p < M := by
    have : p * p ≤ M := by nlinarith [sq p]
    omega
  have hcard_p : (Nat.divisors p).card = 2 := by
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  have h2 := two_mul_card_divisors_le hp.pos hdvd hsq_lt
  omega

/-- **Mod-11 Quadratic Non-Residue Composite Cofactor Lemma**:
If `1 < M`, `¬ M.Prime`, and `M % 11 ∈ {2, 6, 7, 8, 10}`, then `4 ≤ (Nat.divisors M).card`. -/
lemma four_le_card_divisors_of_not_prime_mod_eleven {M : ℕ} (hM : 1 < M) (hnp : ¬ M.Prime)
    (hmod : M % 11 = 2 ∨ M % 11 = 6 ∨ M % 11 = 7 ∨ M % 11 = 8 ∨ M % 11 = 10) :
    4 ≤ (Nat.divisors M).card := by
  let p := M.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ M := M.minFac_dvd
  have hsq_le : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnp
  have hsq_ne : p * p ≠ M := by
    intro heq
    have h := congr_arg (· % 11) heq
    rw [Nat.mul_mod] at h
    have : p % 11 < 11 := Nat.mod_lt p (by decide)
    rcases hmod with h11 | h11 | h11 | h11 | h11 <;> (interval_cases p % 11 <;> omega)
  have hsq_lt : p * p < M := by
    have : p * p ≤ M := by nlinarith [sq p]
    omega
  have hcard_p : (Nat.divisors p).card = 2 := by
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  have h2 := two_mul_card_divisors_le hp.pos hdvd hsq_lt
  omega

/-- **Universal Small-Modulus Remainder Theorem**:
If `L * (L + 1) ≤ n - 1` and `(n - 1) % L + 4 ≤ 2 * (Nat.divisors L).card`, then
`m = L * ((n - 1) / L) < n` satisfies `n + 3 ≤ m + σ 0 m`. -/
lemma small_modulus_witness {n L : ℕ} (hL : 0 < L) (hL_sq : L * (L + 1) ≤ n - 1)
    (hrem : (n - 1) % L + 4 ≤ 2 * (Nat.divisors L).card) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  let N := n - 1
  let m := L * (N / L)
  have hdiv_mod : m + N % L = N := Nat.div_add_mod N L
  have hmod_lt : N % L < L := Nat.mod_lt N hL
  have hL_pos2 : 0 < L * (L + 1) := by positivity
  have hn_pos : 0 < n := by omega
  have hm_lt : m < n := by omega
  have hsq : L * L < m := by nlinarith
  have hdvd : L ∣ m := dvd_mul_right L (N / L)
  have htau : 2 * (Nat.divisors L).card ≤ (Nat.divisors m).card :=
    two_mul_card_divisors_le hL hdvd hsq
  refine ⟨m, hm_lt, ?_⟩
  rw [sigma_zero_eq_card_divisors]
  dsimp [N] at hdiv_mod
  omega

/-- **Remainder-Free Floor-Multiple Witness Lemma**:
For any `0 < x < n`, if `x + 3 ≤ σ 0 (x * ((n - 1) / x))`, then `m = x * ((n - 1) / x) < n`
satisfies `n + 3 ≤ m + σ 0 m`. -/
lemma floor_mul_witness {n x : ℕ} (hx : 0 < x) (hxn : x < n)
    (htau : x + 3 ≤ (σ 0) (x * ((n - 1) / x))) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  have hdiv : x * ((n - 1) / x) + (n - 1) % x = n - 1 := Nat.div_add_mod (n - 1) x
  have hmod : (n - 1) % x < x := Nat.mod_lt (n - 1) hx
  exact ⟨x * ((n - 1) / x), by omega, by omega⟩

/-- **Quotient Divisibility Lemma**:
If `M` divides the floor quotient `(n - 1) / x`, `(x * M) * (x * M + 1) ≤ n - 1`, and
`x + 3 ≤ 2 * (Nat.divisors (x * M)).card`, then `L = x * M` yields a witness `m < n` with
`n + 3 ≤ m + σ 0 m`. -/
lemma quotient_dvd_witness {n x M : ℕ} (hx : 0 < x) (hM : 0 < M)
    (hsq : (x * M) * (x * M + 1) ≤ n - 1)
    (htau : x + 3 ≤ 2 * (Nat.divisors (x * M)).card)
    (hdvd : M ∣ (n - 1) / x) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  rcases hdvd with ⟨q, hq⟩
  have hL : 0 < x * M := Nat.mul_pos hx hM
  have hmod_lt : (n - 1) % x < x := Nat.mod_lt (n - 1) hx
  have hx_le : x ≤ x * M := Nat.le_mul_of_pos_right x hM
  have hdiv_mod : x * ((n - 1) / x) + (n - 1) % x = n - 1 := Nat.div_add_mod (n - 1) x
  have hN_eq : n - 1 = (n - 1) % x + (x * M) * q := by
    calc n - 1 = x * ((n - 1) / x) + (n - 1) % x := hdiv_mod.symm
      _ = x * (M * q) + (n - 1) % x := by rw [hq]
      _ = (n - 1) % x + (x * M) * q := by ring
  have hmod_eq : (n - 1) % (x * M) = (n - 1) % x := by
    conv_lhs => rw [hN_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact small_modulus_witness hL hsq (by omega)

lemma sub_one_div_eq_div_sub_one {n k : ℕ} (hk : 0 < k) (hn : 0 < n) (hdvd : k ∣ n) :
    (n - 1) / k = n / k - 1 := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    omega
  have h1 : k * q - 1 = (k - 1) + k * (q - 1) := by
    have hk1 : 1 ≤ k := hk
    have hq1 : 1 ≤ q := hq
    have hkq1 : 1 ≤ k * q := Nat.mul_pos hk hq
    zify [hk1, hq1, hkq1]
    ring
  rw [h1, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega), zero_add,
    Nat.mul_div_right q hk]

lemma dvd_div_sub_one_witness {n k M : ℕ} (hk : 0 < k) (hM : 0 < M) (hdvd_n : k ∣ n)
    (hsq : (k * M) * (k * M + 1) ≤ n - 1)
    (htau : k + 3 ≤ 2 * (Nat.divisors (k * M)).card)
    (hdvd_q : M ∣ n / k - 1) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  have hn : 0 < n := by
    have : 0 < (k * M) * (k * M + 1) := by positivity
    omega
  rw [← sub_one_div_eq_div_sub_one hk hn hdvd_n] at hdvd_q
  exact quotient_dvd_witness hk hM hsq htau hdvd_q

/-- **Exact Divisor-Quotient Remainder Identity**:
If `a ∣ n` with `0 < a`, `0 < M`, and `0 < n`, then
`(n - 1) % (a * M) = a * ((n / a - 1) % M) + (a - 1)`. -/
lemma sub_one_mod_mul_of_dvd {n a M : ℕ} (ha : 0 < a) (hM : 0 < M) (hn : 0 < n) (hdvd : a ∣ n) :
    (n - 1) % (a * M) = a * ((n / a - 1) % M) + (a - 1) := by
  rcases hdvd with ⟨Q, rfl⟩
  have hQ : 0 < Q := by
    by_contra hQ0
    have : Q = 0 := by omega
    subst this
    omega
  rw [Nat.mul_div_right Q ha]
  set q := (Q - 1) / M
  set r := (Q - 1) % M
  have hdiv_mod : M * q + r = Q - 1 := Nat.div_add_mod (Q - 1) M
  have hmod_lt : r < M := Nat.mod_lt (Q - 1) hM
  have hlt : a * r + (a - 1) < a * M := by
    have hmul : a * r + a ≤ a * M := by
      calc a * r + a = a * (r + 1) := by ring
        _ ≤ a * M := Nat.mul_le_mul_left a (by omega)
    omega
  have h_eq : a * Q - 1 = (a * r + (a - 1)) + (a * M) * q := by
    have hQ_eq : Q = M * q + r + 1 := by omega
    have ha_eq : a = (a - 1) + 1 := by omega
    calc a * Q - 1 = a * (M * q + r + 1) - 1 := by rw [hQ_eq]
      _ = a * (M * q + r) + a - 1 := by ring_nf
      _ = a * (M * q + r) + ((a - 1) + 1) - 1 := by nth_rw 2 [ha_eq]
      _ = a * (M * q + r) + (a - 1) := by omega
      _ = (a * r + (a - 1)) + (a * M) * q := by ring
  rw [h_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **Exact Divisor-Quotient Remainder Witness (`♡_a`)**:
If `a ∣ n`, `(a * M) * (a * M + 1) ≤ n - 1`, and
`a * ((n / a - 1) % M) + a + 3 ≤ 2 * (Nat.divisors (a * M)).card`,
then `L = a * M` yields a witness `m < n` with `n + 3 ≤ m + σ 0 m`. -/
lemma divisor_quotient_remainder_witness {n a M : ℕ} (ha : 0 < a) (hM : 0 < M) (hdvd : a ∣ n)
    (hsq : (a * M) * (a * M + 1) ≤ n - 1)
    (htau : a * ((n / a - 1) % M) + a + 3 ≤ 2 * (Nat.divisors (a * M)).card) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  have hn : 0 < n := by
    have : 0 < (a * M) * (a * M + 1) := by positivity
    omega
  have hL : 0 < a * M := Nat.mul_pos ha hM
  have hmod := sub_one_mod_mul_of_dvd ha hM hn hdvd
  exact small_modulus_witness hL hsq (by omega)

/-- Periodic bootstrap lemma: if `D ∣ n`, `B < n`, and for every residue `r < p - 1`, some
divisor `L ∈ S` of `D * p` satisfies `L * (L + 1) ≤ B` and `(D * r + D - 1) % L + 4 ≤ 2 * τ(L)`,
then any `n > B` with no witness `m < n` must satisfy `D * p ∣ n`. -/
lemma dvd_mul_of_no_witness {n D p B : ℕ} (S : List ℕ)
    (hD : D ∣ n) (hp : 0 < p) (hB : B < n)
    (h : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hS : ∀ r ∈ List.range (p - 1), ∃ L ∈ S,
      0 < L ∧ L ∣ D * p ∧ L * (L + 1) ≤ B ∧
      (D * r + D - 1) % L + 4 ≤ 2 * (Nat.divisors L).card) :
    D * p ∣ n := by
  rcases hD with ⟨k, rfl⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  have hD_pos : 0 < D := by
    by_contra hD0
    have : D = 0 := by omega
    subst this
    omega
  let r := (k - 1) % p
  let q := (k - 1) / p
  have hdiv_mod : p * q + r = k - 1 := Nat.div_add_mod (k - 1) p
  have hr_lt : r < p := Nat.mod_lt (k - 1) hp
  by_cases hr : r = p - 1
  · refine ⟨q + 1, ?_⟩
    have hk_eq : k = p * (q + 1) := by
      calc k = k - 1 + 1 := (Nat.sub_add_cancel hk_pos).symm
        _ = p * q + (p - 1) + 1 := by rw [← hdiv_mod, hr]
        _ = p * q + p := by omega
        _ = p * (q + 1) := by ring
    rw [hk_eq]
    ring
  · have hr_mem : r ∈ List.range (p - 1) := List.mem_range.mpr (by omega)
    rcases hS r hr_mem with ⟨L, _, hL_pos, hL_dvd, hL_sq, hL_rem⟩
    rcases hL_dvd with ⟨t, ht⟩
    have hn_sub : D * k - 1 = (D * r + D - 1) + L * (t * q) := by
      have hk_eq : k = p * q + r + 1 := by omega
      have hDr_pos : 1 ≤ D * r + D := by nlinarith
      have hDk_pos : 1 ≤ D * k := by nlinarith
      zify [hDr_pos, hDk_pos]
      calc (D : ℤ) * (k : ℤ) - 1 = (D : ℤ) * ((p : ℤ) * q + r + 1) - 1 := by
             rw [hk_eq]; push_cast; ring
        _ = (D : ℤ) * r + D - 1 + ((D : ℤ) * p) * q := by ring
        _ = (D : ℤ) * r + D - 1 + ((L : ℤ) * t) * q := by
            have htZ : (D : ℤ) * p = (L : ℤ) * t := by exact_mod_cast ht
            rw [htZ]
        _ = (D : ℤ) * r + D - 1 + (L : ℤ) * (t * q) := by ring
    have hmod_eq : (D * k - 1) % L = (D * r + D - 1) % L := by
      rw [hn_sub, Nat.add_mul_mod_self_left]
    have hL_sq' : L * (L + 1) ≤ D * k - 1 := by omega
    have hL_rem' : (D * k - 1) % L + 4 ≤ 2 * (Nat.divisors L).card := by
      rw [hmod_eq]
      exact hL_rem
    obtain ⟨m, hm_lt, hw⟩ := small_modulus_witness hL_pos hL_sq' hL_rem'
    have := h m hm_lt
    omega

lemma dvd_24_of_no_witness {n : ℕ} (hn : 72 < n) (h : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    24 ∣ n := by
  simpa using dvd_mul_of_no_witness [2, 3, 4, 6, 8] (one_dvd n) (by decide : 0 < 24) hn h
    (by decide)

lemma dvd_360_of_no_witness {n : ℕ} (hn : 342 < n) (h : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    360 ∣ n := by
  have h24 : 24 ∣ n := dvd_24_of_no_witness (by omega) h
  simpa using dvd_mul_of_no_witness [5, 9, 10, 15, 18] h24 (by decide : 0 < 15) hn h
    (by decide)

lemma dvd_2520_of_no_witness {n : ℕ} (hn : 1806 < n) (h : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    2520 ∣ n := by
  have h360 : 360 ∣ n := dvd_360_of_no_witness (by omega) h
  simpa using dvd_mul_of_no_witness [7, 14, 21, 35, 42] h360 (by decide : 0 < 7) hn h
    (by decide)

lemma dvd_27720_of_no_witness {n : ℕ} (hn : 39402 < n) (h : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    27720 ∣ n := by
  have h2520 : 2520 ∣ n := dvd_2520_of_no_witness (by omega) h
  simpa using dvd_mul_of_no_witness [11, 22, 33, 44, 55, 66, 99, 110, 198] h2520
    (by decide : 0 < 11) hn h (by decide)

lemma dvd_360360_of_no_witness {n : ℕ} (hn : 97656 < n) (h : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    360360 ∣ n := by
  have h27720 : 27720 ∣ n := dvd_27720_of_no_witness (by omega) h
  simpa using dvd_mul_of_no_witness [13, 26, 39, 52, 65, 78, 117, 130, 260, 312] h27720
    (by decide : 0 < 13) hn h (by decide)

lemma sigma_zero_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (σ 0) (a * b) = (σ 0) a * (σ 0) b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab


/-- **Prime Cofactor Forcing Lemma**:
If `1 < M`, `s * M < n`, `Nat.Coprime s M`, `M % 3 = 2 ∨ M % 4 = 3`,
`n + 3 ≤ s * M + 4 * (σ 0) s`, and `∀ m < n, m + (σ 0) m ≤ n + 2`, then `M.Prime`. -/
lemma prime_cofactor_of_no_witness {n s M : ℕ} (hM : 1 < M) (hlt : s * M < n)
    (hcop : Nat.Coprime s M) (hmod : M % 3 = 2 ∨ M % 4 = 3)
    (htau : n + 3 ≤ s * M + 4 * (σ 0) s)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    M.Prime := by
  by_contra hnp
  have h4 : 4 ≤ (σ 0) M := by
    rw [sigma_zero_eq_card_divisors]
    exact four_le_card_divisors_of_not_prime hM hnp hmod
  have hmul : 4 * (σ 0) s ≤ (σ 0) (s * M) := by
    rw [sigma_zero_mul_of_coprime hcop]
    nlinarith
  have := h_all (s * M) hlt
  omega

/-- **Congruence-Free Prime Cofactor Forcing Lemma**:
If `1 < M`, `s * M < n`, `Nat.Coprime s M`, `n + 3 ≤ s * M + 3 * (σ 0) s`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, then `M.Prime`. -/
lemma prime_cofactor_of_three_mul {n s M : ℕ} (hM : 1 < M) (hlt : s * M < n)
    (hcop : Nat.Coprime s M) (htau : n + 3 ≤ s * M + 3 * (σ 0) s)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    M.Prime := by
  by_contra hnp
  have h3 : 3 ≤ (σ 0) M := by
    rw [sigma_zero_eq_card_divisors]
    exact three_le_card_divisors_of_not_prime hM hnp
  have hmul : 3 * (σ 0) s ≤ (σ 0) (s * M) := by
    rw [sigma_zero_mul_of_coprime hcop]
    nlinarith
  have := h_all (s * M) hlt
  omega

/-- **Mod-7 Prime Cofactor Forcing Lemma**:
If `1 < M`, `s * M < n`, `Nat.Coprime s M`, `M % 7 = 3 ∨ M % 7 = 5 ∨ M % 7 = 6`,
`n + 3 ≤ s * M + 4 * (σ 0) s`, and `∀ m < n, m + (σ 0) m ≤ n + 2`, then `M.Prime`. -/
lemma prime_cofactor_of_mod_seven {n s M : ℕ} (hM : 1 < M) (hlt : s * M < n)
    (hcop : Nat.Coprime s M) (hmod : M % 7 = 3 ∨ M % 7 = 5 ∨ M % 7 = 6)
    (htau : n + 3 ≤ s * M + 4 * (σ 0) s)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    M.Prime := by
  by_contra hnp
  have h4 : 4 ≤ (σ 0) M := by
    rw [sigma_zero_eq_card_divisors]
    exact four_le_card_divisors_of_not_prime_mod_seven hM hnp hmod
  have hmul : 4 * (σ 0) s ≤ (σ 0) (s * M) := by
    rw [sigma_zero_mul_of_coprime hcop]
    nlinarith
  have := h_all (s * M) hlt
  omega

/-- **Mod-11 Prime Cofactor Forcing Lemma**:
If `1 < M`, `s * M < n`, `Nat.Coprime s M`, `M % 11 ∈ {2, 6, 7, 8, 10}`,
`n + 3 ≤ s * M + 4 * (σ 0) s`, and `∀ m < n, m + (σ 0) m ≤ n + 2`, then `M.Prime`. -/
lemma prime_cofactor_of_mod_eleven {n s M : ℕ} (hM : 1 < M) (hlt : s * M < n)
    (hcop : Nat.Coprime s M)
    (hmod : M % 11 = 2 ∨ M % 11 = 6 ∨ M % 11 = 7 ∨ M % 11 = 8 ∨ M % 11 = 10)
    (htau : n + 3 ≤ s * M + 4 * (σ 0) s)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    M.Prime := by
  by_contra hnp
  have h4 : 4 ≤ (σ 0) M := by
    rw [sigma_zero_eq_card_divisors]
    exact four_le_card_divisors_of_not_prime_mod_eleven hM hnp hmod
  have hmul : 4 * (σ 0) s ≤ (σ 0) (s * M) := by
    rw [sigma_zero_mul_of_coprime hcop]
    nlinarith
  have := h_all (s * M) hlt
  omega

/-- Helper for finite ranges of multiples `n = D * k`: if every `k` in `[k_lo, k_lo + len)`
is refuted either by a small modulus `L ∈ S` or by a coprime product `a * b < D * k` with
`(a, b) ∈ W`, then `n` has a witness. -/
lemma witness_on_multiples {n D k_lo len : ℕ} (S : List ℕ) (W : List (ℕ × ℕ))
    (hD : D ∣ n) (hlo : D * k_lo ≤ n) (hhi : n < D * (k_lo + len))
    (hcheck : ∀ k ∈ List.range' k_lo len,
      (∃ L ∈ S, 0 < L ∧ L * (L + 1) ≤ D * k - 1 ∧
        (D * k - 1) % L + 4 ≤ 2 * (Nat.divisors L).card) ∨
      (∃ p ∈ W, Nat.Coprime p.1 p.2 ∧ p.1 * p.2 < D * k ∧
        D * k + 3 ≤ p.1 * p.2 + (Nat.divisors p.1).card * (Nat.divisors p.2).card)) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  rcases hD with ⟨k, rfl⟩
  have hD_pos : 0 < D := by
    by_contra hD0
    have : D = 0 := by omega
    subst this
    omega
  have hk_lo : k_lo ≤ k := Nat.le_of_mul_le_mul_left hlo hD_pos
  have hk_hi : k < k_lo + len := Nat.lt_of_mul_lt_mul_left hhi
  have hk_mem : k ∈ List.range' k_lo len := List.mem_range'.mpr ⟨k - k_lo, by omega, by omega⟩
  rcases hcheck k hk_mem with ⟨L, _, hL_pos, hL_sq, hL_rem⟩ | ⟨p, _, hcop, hm_lt, hm_w⟩
  · exact small_modulus_witness hL_pos hL_sq hL_rem
  · refine ⟨p.1 * p.2, hm_lt, ?_⟩
    rw [sigma_zero_mul_of_coprime hcop, sigma_zero_eq_card_divisors, sigma_zero_eq_card_divisors]
    exact hm_w

/-- Complete verification for all `24 < n ≤ 97656`. -/
theorem exists_witness_of_le_97656 {n : ℕ} (hn1 : 24 < n) (hn2 : n ≤ 97656) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  by_contra hno
  have h : ∀ m < n, m + (σ 0) m ≤ n + 2 := fun m hm => by
    have : ¬ (n + 3 ≤ m + (σ 0) m) := fun hle => hno ⟨m, hm, hle⟩
    omega
  by_cases h72 : n ≤ 72
  · obtain ⟨m, hm, hw⟩ := witness_on_multiples (D := 1) (k_lo := 25) (len := 48)
      [2, 3, 4, 5, 6] [(5, 6), (5, 9), (7, 8), (7, 10)] (one_dvd n) (by omega) (by omega)
      (by decide)
    have := h m hm; omega
  · have h24 : 24 ∣ n := dvd_24_of_no_witness (by omega) h
    by_cases h342 : n ≤ 342
    · obtain ⟨m, hm, hw⟩ := witness_on_multiples (D := 24) (k_lo := 4) (len := 11)
        [5, 7, 9, 10, 14] [(11, 15)] h24 (by omega) (by omega) (by decide)
      have := h m hm; omega
    · have h360 : 360 ∣ n := dvd_360_of_no_witness (by omega) h
      by_cases h1806 : n ≤ 1806
      · obtain ⟨m, hm, hw⟩ := witness_on_multiples (D := 360) (k_lo := 1) (len := 5)
          [7, 13, 35] [(17, 21), (17, 42)] h360 (by omega) (by omega) (by decide)
        have := h m hm; omega
      · have h2520 : 2520 ∣ n := dvd_2520_of_no_witness (by omega) h
        by_cases h39402 : n ≤ 39402
        · obtain ⟨m, hm, hw⟩ := witness_on_multiples (D := 2520) (k_lo := 1) (len := 15)
            [11, 13, 17, 19, 22, 26, 31, 32, 33, 34, 39, 78] [] h2520 (by omega) (by omega)
            (by decide)
          have := h m hm; omega
        · have h27720 : 27720 ∣ n := dvd_27720_of_no_witness (by omega) h
          obtain ⟨m, hm, hw⟩ := witness_on_multiples (D := 27720) (k_lo := 2) (len := 2)
            [51, 78] [] h27720 (by omega) (by omega) (by decide)
          have := h m hm; omega

set_option maxRecDepth 4000 in
/-- Complete verification for all `24 < n ≤ 36036000`. -/
theorem exists_witness_of_le_36036000 {n : ℕ} (hn1 : 24 < n) (hn2 : n ≤ 36036000) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  by_cases h97656 : n ≤ 97656
  · exact exists_witness_of_le_97656 hn1 h97656
  · by_contra hno
    have h : ∀ m < n, m + (σ 0) m ≤ n + 2 := fun m hm => by
      have : ¬ (n + 3 ≤ m + (σ 0) m) := fun hle => hno ⟨m, hm, hle⟩
      omega
    have h360360 : 360360 ∣ n := dvd_360360_of_no_witness (by omega) h
    obtain ⟨m, hm, hw⟩ := witness_on_multiples (D := 360360) (k_lo := 1) (len := 100)
      [32, 34, 38, 46, 51, 68, 76, 82, 85, 93, 102, 114, 134, 159, 170, 174, 185, 186,
       192, 279, 306, 342, 380] [] h360360 (by omega) (by omega) (by decide)
    have := h m hm; omega

/-- **GCD-Divisor Bootstrap Lemma**:
If `n` has no witness, `d * (d + 1) ≤ n - 1`, and `d + 3 ≤ 2 * (Nat.divisors d).card + Nat.gcd n d`,
then `d ∣ n`. -/
lemma dvd_of_gcd_bootstrap {n d : ℕ} (hd : 0 < d) (hsq : d * (d + 1) ≤ n - 1)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (htau : d + 3 ≤ 2 * (Nat.divisors d).card + Nat.gcd n d) : d ∣ n := by
  by_contra hndvd
  have hmod_pos : 0 < n % d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hmod_lt : n % d < d := Nat.mod_lt n hd
  have hgcd_dvd_mod : Nat.gcd n d ∣ n % d := by
    have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
    have h1 : Nat.gcd n d ∣ n := Nat.gcd_dvd_left n d
    have h2 : Nat.gcd n d ∣ d * (n / d) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right n d) (n / d)
    exact (Nat.dvd_add_right h2).mp (hdiv.symm ▸ h1)
  have hgcd_dvd_sub : Nat.gcd n d ∣ d - n % d :=
    Nat.dvd_sub (Nat.gcd_dvd_right n d) hgcd_dvd_mod
  have hsub_pos : 0 < d - n % d := by omega
  have hgcd_le : Nat.gcd n d ≤ d - n % d := Nat.le_of_dvd hsub_pos hgcd_dvd_sub
  have hn1_mod : (n - 1) % d = n % d - 1 := by
    have hdiv : d * (n / d) + (n % d - 1) = n - 1 := by
      have := Nat.div_add_mod n d
      omega
    have hlt : n % d - 1 < d := by omega
    calc (n - 1) % d = (d * (n / d) + (n % d - 1)) % d := by rw [hdiv]
      _ = (n % d - 1) % d := by rw [Nat.mul_add_mod]
      _ = n % d - 1 := Nat.mod_eq_of_lt hlt
  obtain ⟨m, hm, hw⟩ := small_modulus_witness hd hsq (by omega)
  have := h_all m hm
  omega

/-- **Odd Half-Witness Contradiction**:
If `2 ∣ n` and `u < n / 2` is an odd integer satisfying `n / 2 + 2 ≤ u + σ 0 u`, then
`m = 2 * u < n` is a witness with `n + 4 ≤ m + σ 0 m`. -/
lemma odd_half_witness {n u : ℕ} (h2 : 2 ∣ n) (hu_lt : u < n / 2) (hu_odd : u % 2 = 1)
    (hu_w : n / 2 + 2 ≤ u + (σ 0) u) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  have hcop : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hm_lt : 2 * u < n := by omega
  have htau2 : (σ 0) (2 * u) = 2 * (σ 0) u := by
    have h2_tau : (σ 0) 2 = 2 := by decide
    rw [sigma_zero_mul_of_coprime hcop, h2_tau]
  exact ⟨2 * u, hm_lt, by omega⟩

/-- **Singly-Even Half-Witness Scaling Identity (`u % 4 = 2`)**:
For any integer `u` with `u % 4 = 2`, `2 * σ 0 (2 * u) = 3 * σ 0 u` and `2 ∣ σ 0 u`. -/
lemma sigma_zero_two_mul_of_mod_four_eq_two {u : ℕ} (hu : u % 4 = 2) :
    2 * (σ 0) (2 * u) = 3 * (σ 0) u ∧ 2 ∣ (σ 0) u := by
  have hv_odd : (u / 2) % 2 = 1 := by omega
  have h_eq : u = 2 * (u / 2) := by omega
  have h_eq2 : 2 * u = 4 * (u / 2) := by omega
  have hcop2 : Nat.Coprime 2 (u / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop4 : Nat.Coprime 4 (u / 2) := by
    change Nat.Coprime (2 ^ 2) (u / 2)
    exact hcop2.pow_left 2
  have h2_tau : (σ 0) 2 = 2 := by decide
  have h4_tau : (σ 0) 4 = 3 := by decide
  have htau_u : (σ 0) u = 2 * (σ 0) (u / 2) := by
     conv_lhs => rw [h_eq]
     rw [sigma_zero_mul_of_coprime hcop2, h2_tau]
  have htau_2u : (σ 0) (2 * u) = 3 * (σ 0) (u / 2) := by
    conv_lhs => rw [h_eq2]
    rw [sigma_zero_mul_of_coprime hcop4, h4_tau]
  refine ⟨by omega, ⟨(σ 0) (u / 2), htau_u⟩⟩

/-- **Singly-Even Half-Witness Contradiction (`j ≤ 6`)**:
If `8 ∣ n` and `u < n / 2` satisfies `u % 4 = 2`, `n / 2 - u ≤ 6`, and `n / 2 + 3 ≤ u + σ 0 u`,
then `m = 2 * u < n` is a witness with `n + 3 ≤ m + σ 0 m`. -/
lemma singly_even_half_witness {n u : ℕ} (h8 : 8 ∣ n) (hu_lt : u < n / 2)
    (hu_mod : u % 4 = 2) (hj : n / 2 - u ≤ 6) (hu_w : n / 2 + 3 ≤ u + (σ 0) u) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  obtain ⟨hscale, ⟨k, hk⟩⟩ := sigma_zero_two_mul_of_mod_four_eq_two hu_mod
  exact ⟨2 * u, by omega, by omega⟩

/-- **Doubly-Even Half-Witness Scaling Identity (`u % 8 = 4`)**:
For any integer `u` with `u % 8 = 4`, `3 * σ 0 (2 * u) = 4 * σ 0 u` and `3 ∣ σ 0 u`. -/
lemma sigma_zero_two_mul_of_mod_eight_eq_four {u : ℕ} (hu : u % 8 = 4) :
    3 * (σ 0) (2 * u) = 4 * (σ 0) u ∧ 3 ∣ (σ 0) u := by
  have hv_odd : (u / 4) % 2 = 1 := by omega
  have h_eq : u = 4 * (u / 4) := by omega
  have h_eq2 : 2 * u = 8 * (u / 4) := by omega
  have hcop2 : Nat.Coprime 2 (u / 4) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop4 : Nat.Coprime 4 (u / 4) := by
    change Nat.Coprime (2 ^ 2) (u / 4)
    exact hcop2.pow_left 2
  have hcop8 : Nat.Coprime 8 (u / 4) := by
    change Nat.Coprime (2 ^ 3) (u / 4)
    exact hcop2.pow_left 3
  have h4_tau : (σ 0) 4 = 3 := by decide
  have h8_tau : (σ 0) 8 = 4 := by decide
  have htau_u : (σ 0) u = 3 * (σ 0) (u / 4) := by
    conv_lhs => rw [h_eq]
    rw [sigma_zero_mul_of_coprime hcop4, h4_tau]
  have htau_2u : (σ 0) (2 * u) = 4 * (σ 0) (u / 4) := by
    conv_lhs => rw [h_eq2]
    rw [sigma_zero_mul_of_coprime hcop8, h8_tau]
  refine ⟨by omega, ⟨(σ 0) (u / 4), htau_u⟩⟩

/-- **Doubly-Even Half-Witness Contradiction (`j ≤ 4`)**:
If `16 ∣ n` and `u < n / 2` satisfies `u % 8 = 4`, `n / 2 - u ≤ 4`, and `n / 2 + 3 ≤ u + σ 0 u`,
then `m = 2 * u < n` is a witness with `n + 3 ≤ m + σ 0 m`. -/
lemma doubly_even_half_witness {n u : ℕ} (h16 : 16 ∣ n) (hu_lt : u < n / 2)
    (hu_mod : u % 8 = 4) (hj : n / 2 - u ≤ 4) (hu_w : n / 2 + 3 ≤ u + (σ 0) u) :
    ∃ m < n, n + 3 ≤ m + (σ 0) m := by
  obtain ⟨hscale, ⟨k, hk⟩⟩ := sigma_zero_two_mul_of_mod_eight_eq_four hu_mod
  exact ⟨2 * u, by omega, by omega⟩

/-- **Exact `8 ∥ n` Congruence Reduction (`n % 64 = 56`)**:
If `24 ∣ n`, `37056 < n`, `n` has no witness, and `¬ 16 ∣ n`, then `n % 64 = 56`. -/
lemma mod_64_eq_56_of_not_dvd_16 {n : ℕ} (h24 : 24 ∣ n) (hn : 37056 < n)
    (h : ∀ m < n, m + (σ 0) m ≤ n + 2) (h16 : ¬ 16 ∣ n) :
    n % 64 = 56 := by
  have hnot8 : n % 32 ≠ 8 := by
    intro hmod8
    have hrem : (n - 1) % 32 + 4 ≤ 2 * (Nat.divisors 32).card := by
      have hcard : (Nat.divisors 32).card = 6 := by decide
      omega
    obtain ⟨m, hm, hw⟩ := small_modulus_witness (by decide : 0 < 32) (by omega) hrem
    have := h m hm
    omega
  have hnot24 : n % 64 ≠ 24 := by
    intro hmod24
    have hrem : (n - 1) % 192 + 4 ≤ 2 * (Nat.divisors 192).card := by
      have hcard : (Nat.divisors 192).card = 14 := by decide
      omega
    obtain ⟨m, hm, hw⟩ := small_modulus_witness (by decide : 0 < 192) (by omega) hrem
    have := h m hm
    omega
  omega

/-- **Universal Prime Cofactor Theorem for `d ∣ 12`**:
If `72 ∣ n`, `24 < n`, `n` has no witness, and `d ∈ [1, 2, 3, 4, 6, 12]`, then `n / d - 1` is prime. -/
lemma prime_div_sub_one_of_mem_twelve {n d : ℕ} (h72 : 72 ∣ n) (hn : 24 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (hd : d ∈ ([1, 2, 3, 4, 6, 12] : List ℕ)) :
    (n / d - 1).Prime := by
  rcases h72 with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  have h1 : 1 < 72 * q / d - 1 := by
    fin_cases hd <;> omega
  have hlt : d * (72 * q / d - 1) < 72 * q := by
    fin_cases hd <;> omega
  have hmod3 : (72 * q / d - 1) % 3 = 2 ∨ (72 * q / d - 1) % 4 = 3 := by
    left
    fin_cases hd <;> omega
  have htau : 72 * q + 3 ≤ d * (72 * q / d - 1) + 4 * (σ 0) d := by
    rw [sigma_zero_eq_card_divisors]
    fin_cases hd
    · have : (Nat.divisors 1).card = 1 := by decide
      omega
    · have : (Nat.divisors 2).card = 2 := by decide
      omega
    · have : (Nat.divisors 3).card = 2 := by decide
      omega
    · have : (Nat.divisors 4).card = 3 := by decide
      omega
    · have : (Nat.divisors 6).card = 4 := by decide
      omega
    · have : (Nat.divisors 12).card = 6 := by decide
      omega
  have hcop : Nat.Coprime d (72 * q / d - 1) := by
    rw [Nat.Coprime, Nat.gcd_rec]
    fin_cases hd
    · simp
    · have : (72 * q / 2 - 1) % 2 = 1 := by omega
      rw [this]; decide
    · have : (72 * q / 3 - 1) % 3 = 2 := by omega
      rw [this]; decide
    · have : (72 * q / 4 - 1) % 4 = 1 ∨ (72 * q / 4 - 1) % 4 = 3 := by omega
      rcases this with h | h <;> (rw [h]; decide)
    · have : (72 * q / 6 - 1) % 6 = 5 := by omega
      rw [this]; decide
    · have : (72 * q / 12 - 1) % 12 = 5 ∨ (72 * q / 12 - 1) % 12 = 11 := by omega
      rcases this with h | h <;> (rw [h]; decide)
  exact prime_cofactor_of_no_witness h1 hlt hcop hmod3 htau h_all

/-- **Prime Cofactor Theorem for `k = 8` and `k = 24` when `n % 64 = 56`**:
If `72 ∣ n`, `n % 64 = 56`, `96 < n`, and `n` has no witness, then `(n - 8) / 16` and
`(n - 24) / 96` are both prime. -/
lemma prime_sub_8_and_24_of_mod_64_eq_56 {n : ℕ} (h72 : 72 ∣ n) (h64 : n % 64 = 56)
    (hn : 96 < n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    ((n - 8) / 16).Prime ∧ ((n - 24) / 96).Prime := by
  rcases h72 with ⟨k, hk_eq⟩
  set q := k / 8
  have h_n : n = 576 * q + 504 := by omega
  clear hk_eq h64
  constructor
  · have hM_eq : n - 8 = 16 * ((n - 8) / 16) := by omega
    have h1 : 1 < (n - 8) / 16 := by omega
    have hlt : 16 * ((n - 8) / 16) < n := by omega
    have hmod3 : ((n - 8) / 16) % 3 = 2 ∨ ((n - 8) / 16) % 4 = 3 := by
      right; omega
    have htau : n + 3 ≤ 16 * ((n - 8) / 16) + 4 * (σ 0) 16 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 16).card = 5 := by decide
      omega
    have hcop : Nat.Coprime 16 ((n - 8) / 16) := by
      rw [Nat.Coprime, Nat.gcd_rec]
      have : ((n - 8) / 16) % 16 = 3 ∨ ((n - 8) / 16) % 16 = 7 ∨
             ((n - 8) / 16) % 16 = 11 ∨ ((n - 8) / 16) % 16 = 15 := by omega
      rcases this with h | h | h | h <;> (rw [h]; decide)
    exact prime_cofactor_of_no_witness h1 hlt hcop hmod3 htau h_all
  · have hM_eq : n - 24 = 96 * ((n - 24) / 96) := by omega
    have h1 : 1 < (n - 24) / 96 := by omega
    have hlt : 96 * ((n - 24) / 96) < n := by omega
    have hmod3 : ((n - 24) / 96) % 3 = 2 ∨ ((n - 24) / 96) % 4 = 3 := by
      left; omega
    have htau : n + 3 ≤ 96 * ((n - 24) / 96) + 4 * (σ 0) 96 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 96).card = 12 := by decide
      omega
    have hcop : Nat.Coprime 96 ((n - 24) / 96) := by
      rw [Nat.Coprime, Nat.gcd_rec]
      have : ((n - 24) / 96) % 6 = 5 := by omega
      have hmod96 : ∀ r < 96, r % 6 = 5 → r.gcd 96 = 1 := by decide
      exact hmod96 (((n - 24) / 96) % 96) (Nat.mod_lt _ (by decide)) (by omega)
    exact prime_cofactor_of_no_witness h1 hlt hcop hmod3 htau h_all

/-- **Prime Cofactor Theorem for `d ∈ [8, 24]` when `144 ∣ n`**:
If `144 ∣ n`, `24 < n`, `n` has no witness, and `d ∈ [8, 24]`, then `n / d - 1` is prime. -/
lemma prime_div_sub_one_of_dvd_144 {n d : ℕ} (h144 : 144 ∣ n) (hn : 24 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (hd : d ∈ ([8, 24] : List ℕ)) :
    (n / d - 1).Prime := by
  rcases h144 with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  have h1 : 1 < 144 * q / d - 1 := by fin_cases hd <;> omega
  have hlt : d * (144 * q / d - 1) < 144 * q := by fin_cases hd <;> omega
  have hmod3 : (144 * q / d - 1) % 3 = 2 ∨ (144 * q / d - 1) % 4 = 3 := by
    left; fin_cases hd <;> omega
  have htau : 144 * q + 3 ≤ d * (144 * q / d - 1) + 4 * (σ 0) d := by
    rw [sigma_zero_eq_card_divisors]
    fin_cases hd
    · have : (Nat.divisors 8).card = 4 := by decide
      omega
    · have : (Nat.divisors 24).card = 8 := by decide
      omega
  have hcop : Nat.Coprime d (144 * q / d - 1) := by
    rw [Nat.Coprime, Nat.gcd_rec]
    fin_cases hd
    · have : (144 * q / 8 - 1) % 8 = 1 ∨ (144 * q / 8 - 1) % 8 = 3 ∨
             (144 * q / 8 - 1) % 8 = 5 ∨ (144 * q / 8 - 1) % 8 = 7 := by omega
      rcases this with h | h | h | h <;> (rw [h]; decide)
    · have : (144 * q / 24 - 1) % 6 = 5 := by omega
      have hmod24 : ∀ r < 24, r % 6 = 5 → r.gcd 24 = 1 := by decide
      exact hmod24 ((144 * q / 24 - 1) % 24) (Nat.mod_lt _ (by decide)) (by omega)
  exact prime_cofactor_of_no_witness h1 hlt hcop hmod3 htau h_all

/-- **Prime Cofactor Theorem for `d ∈ [9, 18]` when `216 ∣ n`**:
If `216 ∣ n`, `24 < n`, `n` has no witness, and `d ∈ [9, 18]`, then `n / d - 1` is prime. -/
lemma prime_div_sub_one_of_dvd_216 {n d : ℕ} (h216 : 216 ∣ n) (hn : 24 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (hd : d ∈ ([9, 18] : List ℕ)) :
    (n / d - 1).Prime := by
  rcases h216 with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  have h1 : 1 < 216 * q / d - 1 := by fin_cases hd <;> omega
  have hlt : d * (216 * q / d - 1) < 216 * q := by fin_cases hd <;> omega
  have hmod3 : (216 * q / d - 1) % 3 = 2 ∨ (216 * q / d - 1) % 4 = 3 := by
    left; fin_cases hd <;> omega
  have htau : 216 * q + 3 ≤ d * (216 * q / d - 1) + 4 * (σ 0) d := by
    rw [sigma_zero_eq_card_divisors]
    fin_cases hd
    · have : (Nat.divisors 9).card = 3 := by decide
      omega
    · have : (Nat.divisors 18).card = 6 := by decide
      omega
  have hcop : Nat.Coprime d (216 * q / d - 1) := by
    rw [Nat.Coprime, Nat.gcd_rec]
    fin_cases hd
    · have : (216 * q / 9 - 1) % 3 = 2 := by omega
      have hmod9 : ∀ r < 9, r % 3 = 2 → r.gcd 9 = 1 := by decide
      exact hmod9 ((216 * q / 9 - 1) % 9) (Nat.mod_lt _ (by decide)) (by omega)
    · have : (216 * q / 18 - 1) % 6 = 5 := by omega
      have hmod18 : ∀ r < 18, r % 6 = 5 → r.gcd 18 = 1 := by decide
      exact hmod18 ((216 * q / 18 - 1) % 18) (Nat.mod_lt _ (by decide)) (by omega)
  exact prime_cofactor_of_no_witness h1 hlt hcop hmod3 htau h_all

/-- **Prime Cofactor Theorem for `d ∈ [5, 10, 20]` when `1800 ∣ n`**:
If `1800 ∣ n`, `24 < n`, `n` has no witness, and `d ∈ [5, 10, 20]`, then `n / d - 1` is prime. -/
lemma prime_div_sub_one_of_dvd_1800 {n d : ℕ} (h1800 : 1800 ∣ n) (hn : 24 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (hd : d ∈ ([5, 10, 20] : List ℕ)) :
    (n / d - 1).Prime := by
  rcases h1800 with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  have h1 : 1 < 1800 * q / d - 1 := by fin_cases hd <;> omega
  have hlt : d * (1800 * q / d - 1) < 1800 * q := by fin_cases hd <;> omega
  have hmod3 : (1800 * q / d - 1) % 3 = 2 ∨ (1800 * q / d - 1) % 4 = 3 := by
    left; fin_cases hd <;> omega
  have htau : 1800 * q + 3 ≤ d * (1800 * q / d - 1) + 4 * (σ 0) d := by
    rw [sigma_zero_eq_card_divisors]
    fin_cases hd
    · have : (Nat.divisors 5).card = 2 := by decide
      omega
    · have : (Nat.divisors 10).card = 4 := by decide
      omega
    · have : (Nat.divisors 20).card = 6 := by decide
      omega
  have hcop : Nat.Coprime d (1800 * q / d - 1) := by
    rw [Nat.Coprime, Nat.gcd_rec]
    fin_cases hd
    · have : (1800 * q / 5 - 1) % 5 = 4 := by omega
      rw [this]; decide
    · have : (1800 * q / 10 - 1) % 10 = 9 := by omega
      rw [this]; decide
    · have : (1800 * q / 20 - 1) % 10 = 9 := by omega
      have hmod20 : ∀ r < 20, r % 10 = 9 → r.gcd 20 = 1 := by decide
      exact hmod20 ((1800 * q / 20 - 1) % 20) (Nat.mod_lt _ (by decide)) (by omega)
  exact prime_cofactor_of_no_witness h1 hlt hcop hmod3 htau h_all

/-- **Unconditional Prime Cofactor Dichotomy at `k = 8` and `k = 24`**:
For any `n > 37056` with `72 ∣ n` and no witness, either `16 ∣ n` and both `n / 8 - 1` and
`n / 24 - 1` are prime, or `n % 64 = 56` and both `(n - 8) / 16` and `(n - 24) / 96` are prime. -/
lemma prime_cofactor_8_and_24 {n : ℕ} (h72 : 72 ∣ n) (hn : 37056 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (16 ∣ n ∧ (n / 8 - 1).Prime ∧ (n / 24 - 1).Prime) ∨
    (n % 64 = 56 ∧ ((n - 8) / 16).Prime ∧ ((n - 24) / 96).Prime) := by
  by_cases h16 : 16 ∣ n
  · left
    have h144 : 144 ∣ n := by omega
    exact ⟨h16,
      prime_div_sub_one_of_dvd_144 h144 (by omega) h_all (by decide),
      prime_div_sub_one_of_dvd_144 h144 (by omega) h_all (by decide)⟩
  · right
    have h64 : n % 64 = 56 := mod_64_eq_56_of_not_dvd_16 (by omega) hn h_all h16
    exact ⟨h64, prime_sub_8_and_24_of_mod_64_eq_56 h72 h64 (by omega) h_all⟩

/-- **Unconditional Prime Cofactor Dichotomy at `k = 5`**:
For any `n > 15750` with `360 ∣ n` and no witness, either `¬ 25 ∣ (n - 5)` and `(n / 5 - 1).Prime`,
or `25 ∣ (n - 5)`, `¬ 125 ∣ (n - 5)`, and `((n - 5) / 25).Prime`. -/
lemma prime_cofactor_five {n : ℕ} (h360 : 360 ∣ n) (hn : 15750 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (¬ 25 ∣ (n - 5) ∧ (n / 5 - 1).Prime) ∨
    (25 ∣ (n - 5) ∧ ¬ 125 ∣ (n - 5) ∧ ((n - 5) / 25).Prime) := by
  by_cases h25 : 25 ∣ (n - 5)
  · right
    have h125 : ¬ 125 ∣ (n - 5) := by
      intro hdvd
      have hrem : (n - 1) % 125 + 4 ≤ 2 * (Nat.divisors 125).card := by
        have : (Nat.divisors 125).card = 4 := by decide
        omega
      obtain ⟨m, hm, hw⟩ := small_modulus_witness (by decide : 0 < 125) (by omega) hrem
      have := h_all m hm
      omega
    refine ⟨h25, h125, ?_⟩
    have h1 : 1 < (n - 5) / 25 := by omega
    have hlt : 25 * ((n - 5) / 25) < n := by omega
    have hcop5 : Nat.Coprime 5 ((n - 5) / 25) :=
      ( by decide : Nat.Prime 5 ).coprime_iff_not_dvd.mpr (by omega)
    have hcop25 : Nat.Coprime 25 ((n - 5) / 25) := hcop5.pow_left 2
    have htau : n + 3 ≤ 25 * ((n - 5) / 25) + 3 * (σ 0) 25 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 25).card = 3 := by decide
      omega
    exact prime_cofactor_of_three_mul h1 hlt hcop25 htau h_all
  · left
    refine ⟨h25, ?_⟩
    have h1 : 1 < n / 5 - 1 := by omega
    have hlt : 5 * (n / 5 - 1) < n := by omega
    have hcop5 : Nat.Coprime 5 (n / 5 - 1) :=
      ( by decide : Nat.Prime 5 ).coprime_iff_not_dvd.mpr (by omega)
    have hmod3 : (n / 5 - 1) % 3 = 2 ∨ (n / 5 - 1) % 4 = 3 := by left; omega
    have htau : n + 3 ≤ 5 * (n / 5 - 1) + 4 * (σ 0) 5 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 5).card = 2 := by decide
      omega
    exact prime_cofactor_of_no_witness h1 hlt hcop5 hmod3 htau h_all

/-- **Unconditional Prime Cofactor Dichotomy at `k = 10`**:
For any `n > 62750` with `360 ∣ n` and no witness, either `¬ 50 ∣ (n - 10)` and `(n / 10 - 1).Prime`,
or `50 ∣ (n - 10)`, `¬ 250 ∣ (n - 10)`, and `((n - 10) / 50).Prime`. -/
lemma prime_cofactor_ten {n : ℕ} (h360 : 360 ∣ n) (hn : 62750 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (¬ 50 ∣ (n - 10) ∧ (n / 10 - 1).Prime) ∨
    (50 ∣ (n - 10) ∧ ¬ 250 ∣ (n - 10) ∧ ((n - 10) / 50).Prime) := by
  by_cases h50 : 50 ∣ (n - 10)
  · right
    have h250 : ¬ 250 ∣ (n - 10) := by
      intro hdvd
      have hrem : (n - 1) % 250 + 4 ≤ 2 * (Nat.divisors 250).card := by
        have : (Nat.divisors 250).card = 8 := by decide
        omega
      obtain ⟨m, hm, hw⟩ := small_modulus_witness (by decide : 0 < 250) (by omega) hrem
      have := h_all m hm
      omega
    refine ⟨h50, h250, ?_⟩
    have h1 : 1 < (n - 10) / 50 := by omega
    have hlt : 50 * ((n - 10) / 50) < n := by omega
    have hcop2 : Nat.Coprime 2 ((n - 10) / 50) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop5 : Nat.Coprime 5 ((n - 10) / 50) :=
      (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)
    have hcop50 : Nat.Coprime 50 ((n - 10) / 50) := hcop2.mul_left (hcop5.pow_left 2)
    have htau : n + 3 ≤ 50 * ((n - 10) / 50) + 3 * (σ 0) 50 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 50).card = 6 := by decide
      omega
    exact prime_cofactor_of_three_mul h1 hlt hcop50 htau h_all
  · left
    refine ⟨h50, ?_⟩
    have h1 : 1 < n / 10 - 1 := by omega
    have hlt : 10 * (n / 10 - 1) < n := by omega
    have hcop2 : Nat.Coprime 2 (n / 10 - 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop5 : Nat.Coprime 5 (n / 10 - 1) :=
      (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)
    have hcop10 : Nat.Coprime 10 (n / 10 - 1) := hcop2.mul_left hcop5
    have hmod3 : (n / 10 - 1) % 3 = 2 ∨ (n / 10 - 1) % 4 = 3 := by left; omega
    have htau : n + 3 ≤ 10 * (n / 10 - 1) + 4 * (σ 0) 10 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 10).card = 4 := by decide
      omega
    exact prime_cofactor_of_no_witness h1 hlt hcop10 hmod3 htau h_all

/-- **Unconditional Prime Cofactor Dichotomy at `k = 20`**:
For any `n > 250500` with `360 ∣ n` and no witness, either `¬ 100 ∣ (n - 20)` and `(n / 20 - 1).Prime`,
or `100 ∣ (n - 20)`, `¬ 500 ∣ (n - 20)`, and `((n - 20) / 100).Prime`. -/
lemma prime_cofactor_twenty {n : ℕ} (h360 : 360 ∣ n) (hn : 250500 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (¬ 100 ∣ (n - 20) ∧ (n / 20 - 1).Prime) ∨
    (100 ∣ (n - 20) ∧ ¬ 500 ∣ (n - 20) ∧ ((n - 20) / 100).Prime) := by
  by_cases h100 : 100 ∣ (n - 20)
  · right
    have h500 : ¬ 500 ∣ (n - 20) := by
      intro hdvd
      have hrem : (n - 1) % 500 + 4 ≤ 2 * (Nat.divisors 500).card := by
        have : (Nat.divisors 500).card = 12 := by decide
        omega
      obtain ⟨m, hm, hw⟩ := small_modulus_witness (by decide : 0 < 500) (by omega) hrem
      have := h_all m hm
      omega
    refine ⟨h100, h500, ?_⟩
    have h1 : 1 < (n - 20) / 100 := by omega
    have hlt : 100 * ((n - 20) / 100) < n := by omega
    have hcop2 : Nat.Coprime 2 ((n - 20) / 100) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop5 : Nat.Coprime 5 ((n - 20) / 100) :=
      (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)
    have hcop100 : Nat.Coprime 100 ((n - 20) / 100) := (hcop2.pow_left 2).mul_left (hcop5.pow_left 2)
    have htau : n + 3 ≤ 100 * ((n - 20) / 100) + 3 * (σ 0) 100 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 100).card = 9 := by decide
      omega
    exact prime_cofactor_of_three_mul h1 hlt hcop100 htau h_all
  · left
    refine ⟨h100, ?_⟩
    have h1 : 1 < n / 20 - 1 := by omega
    have hlt : 20 * (n / 20 - 1) < n := by omega
    have hcop2 : Nat.Coprime 2 (n / 20 - 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop5 : Nat.Coprime 5 (n / 20 - 1) :=
      (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)
    have hcop20 : Nat.Coprime 20 (n / 20 - 1) := (hcop2.pow_left 2).mul_left hcop5
    have hmod3 : (n / 20 - 1) % 3 = 2 ∨ (n / 20 - 1) % 4 = 3 := by left; omega
    have htau : n + 3 ≤ 20 * (n / 20 - 1) + 4 * (σ 0) 20 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 20).card = 6 := by decide
      omega
    exact prime_cofactor_of_no_witness h1 hlt hcop20 hmod3 htau h_all

/-- **Unconditional Prime Cofactor Trichotomy at `k = 9`**:
For any `n > 59292` with `72 ∣ n` and no witness, either `(n / 9 - 1).Prime`,
or `27 ∣ (n - 9) ∧ ((n - 9) / 27).Prime`, or `81 ∣ (n - 9) ∧ ((n - 9) / 81).Prime`. -/
lemma prime_cofactor_nine {n : ℕ} (h72 : 72 ∣ n) (hn : 59292 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (n / 9 - 1).Prime ∨ (27 ∣ (n - 9) ∧ ((n - 9) / 27).Prime) ∨
    (81 ∣ (n - 9) ∧ ((n - 9) / 81).Prime) := by
  by_cases h27 : 27 ∣ (n - 9)
  · right
    by_cases h81 : 81 ∣ (n - 9)
    · right
      have h243 : ¬ 243 ∣ (n - 9) := by
        intro hdvd
        have hrem : (n - 1) % 243 + 4 ≤ 2 * (Nat.divisors 243).card := by
          have : (Nat.divisors 243).card = 6 := by decide
          omega
        obtain ⟨m, hm, hw⟩ := small_modulus_witness (by decide : 0 < 243) (by omega) hrem
        have := h_all m hm
        omega
      have h1 : 1 < (n - 9) / 81 := by omega
      have hlt : 81 * ((n - 9) / 81) < n := by omega
      have hcop3 : Nat.Coprime 3 ((n - 9) / 81) :=
        (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
      have hcop81 : Nat.Coprime 81 ((n - 9) / 81) := hcop3.pow_left 4
      have htau : n + 3 ≤ 81 * ((n - 9) / 81) + 3 * (σ 0) 81 := by
        rw [sigma_zero_eq_card_divisors]
        have : (Nat.divisors 81).card = 5 := by decide
        omega
      exact ⟨h81, prime_cofactor_of_three_mul h1 hlt hcop81 htau h_all⟩
    · left
      have h1 : 1 < (n - 9) / 27 := by omega
      have hlt : 27 * ((n - 9) / 27) < n := by omega
      have hcop3 : Nat.Coprime 3 ((n - 9) / 27) :=
        (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
      have hcop27 : Nat.Coprime 27 ((n - 9) / 27) := hcop3.pow_left 3
      have htau : n + 3 ≤ 27 * ((n - 9) / 27) + 3 * (σ 0) 27 := by
        rw [sigma_zero_eq_card_divisors]
        have : (Nat.divisors 27).card = 4 := by decide
        omega
      exact ⟨h27, prime_cofactor_of_three_mul h1 hlt hcop27 htau h_all⟩
  · left
    have h1 : 1 < n / 9 - 1 := by omega
    have hlt : 9 * (n / 9 - 1) < n := by omega
    have hcop3 : Nat.Coprime 3 (n / 9 - 1) :=
      (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
    have hcop9 : Nat.Coprime 9 (n / 9 - 1) := hcop3.pow_left 2
    have hmod4 : (n / 9 - 1) % 3 = 2 ∨ (n / 9 - 1) % 4 = 3 := by right; omega
    have htau : n + 3 ≤ 9 * (n / 9 - 1) + 4 * (σ 0) 9 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 9).card = 3 := by decide
      omega
    exact prime_cofactor_of_no_witness h1 hlt hcop9 hmod4 htau h_all

/-- **Unconditional Prime Cofactor Trichotomy at `k = 18`**:
For any `n > 236682` with `72 ∣ n` and no witness, either `(n / 18 - 1).Prime`,
or `54 ∣ (n - 18) ∧ ((n - 18) / 54).Prime`, or `162 ∣ (n - 18) ∧ ((n - 18) / 162).Prime`. -/
lemma prime_cofactor_eighteen {n : ℕ} (h72 : 72 ∣ n) (hn : 236682 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (n / 18 - 1).Prime ∨ (54 ∣ (n - 18) ∧ ((n - 18) / 54).Prime) ∨
    (162 ∣ (n - 18) ∧ ((n - 18) / 162).Prime) := by
  by_cases h54 : 54 ∣ (n - 18)
  · right
    by_cases h162 : 162 ∣ (n - 18)
    · right
      have h486 : ¬ 486 ∣ (n - 18) := by
        intro hdvd
        have hrem : (n - 1) % 486 + 4 ≤ 2 * (Nat.divisors 486).card := by
          have : (Nat.divisors 486).card = 12 := by decide
          omega
        obtain ⟨m, hm, hw⟩ := small_modulus_witness (by decide : 0 < 486) (by omega) hrem
        have := h_all m hm
        omega
      have h1 : 1 < (n - 18) / 162 := by omega
      have hlt : 162 * ((n - 18) / 162) < n := by omega
      have hcop2 : Nat.Coprime 2 ((n - 18) / 162) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hcop3 : Nat.Coprime 3 ((n - 18) / 162) :=
        (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
      have hcop162 : Nat.Coprime 162 ((n - 18) / 162) := hcop2.mul_left (hcop3.pow_left 4)
      have htau : n + 3 ≤ 162 * ((n - 18) / 162) + 3 * (σ 0) 162 := by
        rw [sigma_zero_eq_card_divisors]
        have : (Nat.divisors 162).card = 10 := by decide
        omega
      exact ⟨h162, prime_cofactor_of_three_mul h1 hlt hcop162 htau h_all⟩
    · left
      have h1 : 1 < (n - 18) / 54 := by omega
      have hlt : 54 * ((n - 18) / 54) < n := by omega
      have hcop2 : Nat.Coprime 2 ((n - 18) / 54) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hcop3 : Nat.Coprime 3 ((n - 18) / 54) :=
        (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
      have hcop54 : Nat.Coprime 54 ((n - 18) / 54) := hcop2.mul_left (hcop3.pow_left 3)
      have htau : n + 3 ≤ 54 * ((n - 18) / 54) + 3 * (σ 0) 54 := by
        rw [sigma_zero_eq_card_divisors]
        have : (Nat.divisors 54).card = 8 := by decide
        omega
      exact ⟨h54, prime_cofactor_of_three_mul h1 hlt hcop54 htau h_all⟩
  · left
    have h1 : 1 < n / 18 - 1 := by omega
    have hlt : 18 * (n / 18 - 1) < n := by omega
    have hcop2 : Nat.Coprime 2 (n / 18 - 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop3 : Nat.Coprime 3 (n / 18 - 1) :=
      (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
    have hcop18 : Nat.Coprime 18 (n / 18 - 1) := hcop2.mul_left (hcop3.pow_left 2)
    have hmod4 : (n / 18 - 1) % 3 = 2 ∨ (n / 18 - 1) % 4 = 3 := by right; omega
    have htau : n + 3 ≤ 18 * (n / 18 - 1) + 4 * (σ 0) 18 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 18).card = 6 := by decide
      omega
    exact prime_cofactor_of_no_witness h1 hlt hcop18 hmod4 htau h_all

/-- **Unconditional Prime Cofactor Theorem at `k = 16` when `16 ∣ n`**:
For any `n > 262656` with `504 ∣ n`, `16 ∣ n`, and no witness, one of `(n / 16 - 1)`,
`((n - 16) / 32)`, `((n - 16) / 64)`, `((n - 16) / 128)`, `((n - 16) / 256)` is prime. -/
lemma prime_cofactor_sixteen {n : ℕ} (h504 : 504 ∣ n) (h16 : 16 ∣ n) (hn : 262656 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (n / 16 - 1).Prime ∨ ((n - 16) / 32).Prime ∨ ((n - 16) / 64).Prime ∨
    ((n - 16) / 128).Prime ∨ ((n - 16) / 256).Prime := by
  by_cases h32 : 32 ∣ (n - 16)
  · right
    by_cases h64 : 64 ∣ (n - 16)
    · right
      by_cases h128 : 128 ∣ (n - 16)
      · right
        by_cases h256 : 256 ∣ (n - 16)
        · right
          have h512 : ¬ 512 ∣ (n - 16) := by
            intro hdvd
            have hrem : (n - 1) % 512 + 4 ≤ 2 * (Nat.divisors 512).card := by
              have : (Nat.divisors 512).card = 10 := by decide
              omega
            obtain ⟨m, hm, hw⟩ := small_modulus_witness (by decide : 0 < 512) (by omega) hrem
            have := h_all m hm
            omega
          have h1 : 1 < (n - 16) / 256 := by omega
          have hlt : 256 * ((n - 16) / 256) < n := by omega
          have hcop2 : Nat.Coprime 2 ((n - 16) / 256) :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have hcop256 : Nat.Coprime 256 ((n - 16) / 256) := hcop2.pow_left 8
          have htau : n + 3 ≤ 256 * ((n - 16) / 256) + 3 * (σ 0) 256 := by
            rw [sigma_zero_eq_card_divisors]
            have : (Nat.divisors 256).card = 9 := by decide
            omega
          exact prime_cofactor_of_three_mul h1 hlt hcop256 htau h_all
        · left
          have h1 : 1 < (n - 16) / 128 := by omega
          have hlt : 128 * ((n - 16) / 128) < n := by omega
          have hcop2 : Nat.Coprime 2 ((n - 16) / 128) :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have hcop128 : Nat.Coprime 128 ((n - 16) / 128) := hcop2.pow_left 7
          have htau : n + 3 ≤ 128 * ((n - 16) / 128) + 3 * (σ 0) 128 := by
            rw [sigma_zero_eq_card_divisors]
            have : (Nat.divisors 128).card = 8 := by decide
            omega
          exact prime_cofactor_of_three_mul h1 hlt hcop128 htau h_all
      · left
        have h1 : 1 < (n - 16) / 64 := by omega
        have hlt : 64 * ((n - 16) / 64) < n := by omega
        have hcop2 : Nat.Coprime 2 ((n - 16) / 64) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have hcop64 : Nat.Coprime 64 ((n - 16) / 64) := hcop2.pow_left 6
        have htau : n + 3 ≤ 64 * ((n - 16) / 64) + 3 * (σ 0) 64 := by
          rw [sigma_zero_eq_card_divisors]
          have : (Nat.divisors 64).card = 7 := by decide
          omega
        exact prime_cofactor_of_three_mul h1 hlt hcop64 htau h_all
    · left
      have h1 : 1 < (n - 16) / 32 := by omega
      have hlt : 32 * ((n - 16) / 32) < n := by omega
      have hcop2 : Nat.Coprime 2 ((n - 16) / 32) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hcop32 : Nat.Coprime 32 ((n - 16) / 32) := hcop2.pow_left 5
      have hmod7 : ((n - 16) / 32) % 7 = 3 ∨ ((n - 16) / 32) % 7 = 5 ∨ ((n - 16) / 32) % 7 = 6 := by
        left; omega
      have htau : n + 3 ≤ 32 * ((n - 16) / 32) + 4 * (σ 0) 32 := by
        rw [sigma_zero_eq_card_divisors]
        have : (Nat.divisors 32).card = 6 := by decide
        omega
      exact prime_cofactor_of_mod_seven h1 hlt hcop32 hmod7 htau h_all
  · left
    have h1 : 1 < n / 16 - 1 := by omega
    have hlt : 16 * (n / 16 - 1) < n := by omega
    have hcop2 : Nat.Coprime 2 (n / 16 - 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop16 : Nat.Coprime 16 (n / 16 - 1) := hcop2.pow_left 4
    have hmod3 : (n / 16 - 1) % 3 = 2 ∨ (n / 16 - 1) % 4 = 3 := by left; omega
    have htau : n + 3 ≤ 16 * (n / 16 - 1) + 4 * (σ 0) 16 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 16).card = 5 := by decide
      omega
    exact prime_cofactor_of_no_witness h1 hlt hcop16 hmod3 htau h_all

/-- No prime `q ≥ 7` divides any divisor `s` of `2 ^ 8 * 3 ^ 4 * 5 ^ 2 = 518400`. -/
lemma not_dvd_of_prime_ge_seven_of_dvd_smooth {q s : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hs : s ∣ 518400) : ¬ q ∣ s := by
  intro hdvd
  have h1 : q ∣ (2 ^ 8 * 3 ^ 4) * 5 ^ 2 := dvd_trans hdvd hs
  rcases hq.dvd_mul.mp h1 with h23 | h5
  · rcases hq.dvd_mul.mp h23 with h2 | h3
    · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h2); omega
    · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
  · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h5); omega

/-- **Universal Forbidden Prime Divisor Lemma**:
If `m = s * P` where `s ∣ 518400` and `P` is prime, then no prime `q` with `7 ≤ q < P`
divides `m`. -/
lemma not_dvd_of_prime_cofactor {m s P q : ℕ} (hm : m = s * P) (hs : s ∣ 518400)
    (hP : P.Prime) (hq : q.Prime) (hq7 : 7 ≤ q) (hqP : q < P) :
    ¬ q ∣ m := by
  intro hdvd
  rw [hm] at hdvd
  rcases hq.dvd_mul.mp hdvd with hqs | hqP_dvd
  · exact not_dvd_of_prime_ge_seven_of_dvd_smooth hq hq7 hs hqs
  · rcases (Nat.dvd_prime hP).mp hqP_dvd with hq1 | hq_eq
    · have := hq.one_lt; omega
    · omega

/-- **Universal `S₁₃` Forbidden Prime Factor Theorem**:
For any `n > 262656` with `360 ∣ n` and no witness, any `k ∈ [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24]`,
and any prime `q` with `7 ≤ q < (n - 24) / 162`, `¬ q ∣ (n - k)`. -/
lemma not_dvd_sub_of_mem_S13 {n k q : ℕ} (h360 : 360 ∣ n) (hn : 262656 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hk : k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24] : List ℕ))
    (hq : q.Prime) (hq7 : 7 ≤ q) (hq_lt : q < (n - 24) / 162) :
    ¬ q ∣ (n - k) := by
  have h72 : 72 ∣ n := dvd_trans (by decide : 72 ∣ 360) h360
  fin_cases hk
  · exact not_dvd_of_prime_cofactor (s := 1) (P := n / 1 - 1) (by omega) (by decide)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide)) hq hq7 (by omega)
  · exact not_dvd_of_prime_cofactor (s := 2) (P := n / 2 - 1) (by omega) (by decide)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide)) hq hq7 (by omega)
  · exact not_dvd_of_prime_cofactor (s := 3) (P := n / 3 - 1) (by omega) (by decide)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide)) hq hq7 (by omega)
  · exact not_dvd_of_prime_cofactor (s := 4) (P := n / 4 - 1) (by omega) (by decide)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide)) hq hq7 (by omega)
  · rcases prime_cofactor_five h360 (by omega) h_all with ⟨_, hP⟩ | ⟨h25, _, hP⟩
    · exact not_dvd_of_prime_cofactor (s := 5) (P := n / 5 - 1) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 25) (P := (n - 5) / 25) (by omega) (by decide) hP hq hq7 (by omega)
  · exact not_dvd_of_prime_cofactor (s := 6) (P := n / 6 - 1) (by omega) (by decide)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide)) hq hq7 (by omega)
  · rcases prime_cofactor_8_and_24 h72 (by omega) h_all with ⟨h16, hP, _⟩ | ⟨h64, hP, _⟩
    · exact not_dvd_of_prime_cofactor (s := 8) (P := n / 8 - 1) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 16) (P := (n - 8) / 16) (by omega) (by decide) hP hq hq7 (by omega)
  · rcases prime_cofactor_nine h72 (by omega) h_all with hP | ⟨h27, hP⟩ | ⟨h81, hP⟩
    · exact not_dvd_of_prime_cofactor (s := 9) (P := n / 9 - 1) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 27) (P := (n - 9) / 27) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 81) (P := (n - 9) / 81) (by omega) (by decide) hP hq hq7 (by omega)
  · rcases prime_cofactor_ten h360 (by omega) h_all with ⟨_, hP⟩ | ⟨h50, _, hP⟩
    · exact not_dvd_of_prime_cofactor (s := 10) (P := n / 10 - 1) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 50) (P := (n - 10) / 50) (by omega) (by decide) hP hq hq7 (by omega)
  · exact not_dvd_of_prime_cofactor (s := 12) (P := n / 12 - 1) (by omega) (by decide)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide)) hq hq7 (by omega)
  · rcases prime_cofactor_eighteen h72 (by omega) h_all with hP | ⟨h54, hP⟩ | ⟨h162, hP⟩
    · exact not_dvd_of_prime_cofactor (s := 18) (P := n / 18 - 1) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 54) (P := (n - 18) / 54) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 162) (P := (n - 18) / 162) (by omega) (by decide) hP hq hq7 (by omega)
  · rcases prime_cofactor_twenty h360 (by omega) h_all with ⟨_, hP⟩ | ⟨h100, _, hP⟩
    · exact not_dvd_of_prime_cofactor (s := 20) (P := n / 20 - 1) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 100) (P := (n - 20) / 100) (by omega) (by decide) hP hq hq7 (by omega)
  · rcases prime_cofactor_8_and_24 h72 (by omega) h_all with ⟨h16, _, hP⟩ | ⟨h64, _, hP⟩
    · exact not_dvd_of_prime_cofactor (s := 24) (P := n / 24 - 1) (by omega) (by decide) hP hq hq7 (by omega)
    · exact not_dvd_of_prime_cofactor (s := 96) (P := (n - 24) / 96) (by omega) (by decide) hP hq hq7 (by omega)

/-- **Universal Forbidden Divisor Interval Lemma**:
If `m = s * P` where `0 < s < d < P` and `P` is prime, then `¬ d ∣ m`. -/
lemma not_dvd_of_prime_cofactor_interval {m s P d : ℕ} (hm : m = s * P)
    (hs0 : 0 < s) (hsd : s < d) (hdP : d < P) (hP : P.Prime) :
    ¬ d ∣ m := by
  intro hdvd
  rw [hm] at hdvd
  have hcop : Nat.Coprime d P := (hP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hdP)).symm
  have hd_dvd_s : d ∣ s := hcop.dvd_of_dvd_mul_right hdvd
  have := Nat.le_of_dvd hs0 hd_dvd_s
  omega

/-- **Universal `S₁₃` Forbidden Divisor Interval Theorem**:
For any `n > 262656` with `360 ∣ n` and no witness, any `k ∈ [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24]`,
and any integer `d` with `162 < d < (n - 24) / 162`, `¬ d ∣ (n - k)`. -/
lemma not_dvd_sub_of_mem_S13_interval {n k d : ℕ} (h360 : 360 ∣ n) (hn : 262656 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hk : k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24] : List ℕ))
    (hd_gt : 162 < d) (hd_lt : d < (n - 24) / 162) :
    ¬ d ∣ (n - k) := by
  have h72 : 72 ∣ n := dvd_trans (by decide : 72 ∣ 360) h360
  fin_cases hk
  · exact not_dvd_of_prime_cofactor_interval (s := 1) (P := n / 1 - 1) (by omega) (by decide) (by omega) (by omega)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide))
  · exact not_dvd_of_prime_cofactor_interval (s := 2) (P := n / 2 - 1) (by omega) (by decide) (by omega) (by omega)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide))
  · exact not_dvd_of_prime_cofactor_interval (s := 3) (P := n / 3 - 1) (by omega) (by decide) (by omega) (by omega)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide))
  · exact not_dvd_of_prime_cofactor_interval (s := 4) (P := n / 4 - 1) (by omega) (by decide) (by omega) (by omega)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide))
  · rcases prime_cofactor_five h360 (by omega) h_all with ⟨_, hP⟩ | ⟨h25, _, hP⟩
    · exact not_dvd_of_prime_cofactor_interval (s := 5) (P := n / 5 - 1) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 25) (P := (n - 5) / 25) (by omega) (by decide) (by omega) (by omega) hP
  · exact not_dvd_of_prime_cofactor_interval (s := 6) (P := n / 6 - 1) (by omega) (by decide) (by omega) (by omega)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide))
  · rcases prime_cofactor_8_and_24 h72 (by omega) h_all with ⟨h16, hP, _⟩ | ⟨h64, hP, _⟩
    · exact not_dvd_of_prime_cofactor_interval (s := 8) (P := n / 8 - 1) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 16) (P := (n - 8) / 16) (by omega) (by decide) (by omega) (by omega) hP
  · rcases prime_cofactor_nine h72 (by omega) h_all with hP | ⟨h27, hP⟩ | ⟨h81, hP⟩
    · exact not_dvd_of_prime_cofactor_interval (s := 9) (P := n / 9 - 1) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 27) (P := (n - 9) / 27) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 81) (P := (n - 9) / 81) (by omega) (by decide) (by omega) (by omega) hP
  · rcases prime_cofactor_ten h360 (by omega) h_all with ⟨_, hP⟩ | ⟨h50, _, hP⟩
    · exact not_dvd_of_prime_cofactor_interval (s := 10) (P := n / 10 - 1) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 50) (P := (n - 10) / 50) (by omega) (by decide) (by omega) (by omega) hP
  · exact not_dvd_of_prime_cofactor_interval (s := 12) (P := n / 12 - 1) (by omega) (by decide) (by omega) (by omega)
      (prime_div_sub_one_of_mem_twelve h72 (by omega) h_all (by decide))
  · rcases prime_cofactor_eighteen h72 (by omega) h_all with hP | ⟨h54, hP⟩ | ⟨h162, hP⟩
    · exact not_dvd_of_prime_cofactor_interval (s := 18) (P := n / 18 - 1) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 54) (P := (n - 18) / 54) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 162) (P := (n - 18) / 162) (by omega) (by decide) (by omega) (by omega) hP
  · rcases prime_cofactor_twenty h360 (by omega) h_all with ⟨_, hP⟩ | ⟨h100, _, hP⟩
    · exact not_dvd_of_prime_cofactor_interval (s := 20) (P := n / 20 - 1) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 100) (P := (n - 20) / 100) (by omega) (by decide) (by omega) (by omega) hP
  · rcases prime_cofactor_8_and_24 h72 (by omega) h_all with ⟨h16, _, hP⟩ | ⟨h64, _, hP⟩
    · exact not_dvd_of_prime_cofactor_interval (s := 24) (P := n / 24 - 1) (by omega) (by decide) (by omega) (by omega) hP
    · exact not_dvd_of_prime_cofactor_interval (s := 96) (P := (n - 24) / 96) (by omega) (by decide) (by omega) (by omega) hP

/-- **Exact Modulo 17 Residue Elimination Theorem**:
For any `n > 262656` with `360 ∣ n` and no witness, `(n % 17) ∈ [0, 11, 13, 14, 15, 16]`. -/
lemma mod_seventeen_mem_of_no_witness {n : ℕ} (h360 : 360 ∣ n) (hn : 262656 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    n % 17 ∈ ([0, 11, 13, 14, 15, 16] : List ℕ) := by
  have hnot : ∀ k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24] : List ℕ), n % 17 ≠ k % 17 := by
    intro k hk heq
    have hdvd : 17 ∣ (n - k) := by omega
    exact not_dvd_sub_of_mem_S13 h360 hn h_all hk (by decide) (by decide) (by omega) hdvd
  have h1 := hnot 1 (by decide)
  have h2 := hnot 2 (by decide)
  have h3 := hnot 3 (by decide)
  have h4 := hnot 4 (by decide)
  have h5 := hnot 5 (by decide)
  have h6 := hnot 6 (by decide)
  have h8 := hnot 8 (by decide)
  have h9 := hnot 9 (by decide)
  have h10 := hnot 10 (by decide)
  have h12 := hnot 12 (by decide)
  have h24 := hnot 24 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- **Odd Half-Quotient Witness Bound**:
If `n` has no witness and `u < n / 2` is odd (`Nat.Coprime 2 u`), then `u + (σ 0) u ≤ n / 2 + 1`. -/
lemma odd_half_witness_bound {n u : ℕ} (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hu : u < n / 2) (hcop : Nat.Coprime 2 u) :
    u + (σ 0) u ≤ n / 2 + 1 := by
  have h2u : 2 * u < n := by omega
  have h_le := h_all (2 * u) h2u
  have h_mul : (σ 0) (2 * u) = 2 * (σ 0) u := by
    rw [sigma_zero_mul_of_coprime hcop, sigma_zero_eq_card_divisors]
    have h2 : (Nat.divisors 2).card = 2 := by decide
    rw [h2]
  omega

/-- **Twelfth-Quotient Witness Bound**:
If `6 ∣ n`, `n` has no witness, and `u < n / 12` satisfies `Nat.Coprime 12 u`, then
`2 * u + (σ 0) u ≤ n / 6`. -/
lemma coprime_twelve_witness_bound {n u : ℕ} (h6 : 6 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hu : u < n / 12) (hcop : Nat.Coprime 12 u) :
    2 * u + (σ 0) u ≤ n / 6 := by
  have h12u : 12 * u < n := by omega
  have h_le := h_all (12 * u) h12u
  have h_mul : (σ 0) (12 * u) = 6 * (σ 0) u := by
    rw [sigma_zero_mul_of_coprime hcop, sigma_zero_eq_card_divisors]
    have h12 : (Nat.divisors 12).card = 6 := by decide
    rw [h12]
  omega

/-- **Largest Sub-Sqrt Divisor Lower Bound (`Q < L * L`)**:
Let `L` be the largest divisor of `m` with `L ≤ Q`, where `m < (Q + 1) ^ 2`.
If the complementary cofactor `m / L > 1` is composite (`¬ (m / L).Prime`), then
`Q < L * (m / L).minFac` and `Q < L * L`. -/
lemma sq_lt_of_not_prime_cofactor {m Q L : ℕ} (hm : m < (Q + 1) ^ 2)
    (hL_dvd : L ∣ m) (hL_le : L ≤ Q) (hL_max : ∀ d, d ∣ m → d ≤ Q → d ≤ L)
    (hM1 : 1 < m / L) (hnp : ¬ (m / L).Prime) :
    Q < L * (m / L).minFac ∧ Q < L * L := by
  set M := m / L
  set p := M.minFac
  have hLM : L * M = m := Nat.mul_div_cancel' hL_dvd
  have hL_pos : 0 < L := by
    by_contra h0
    have : L = 0 := by omega
    subst this
    simp [M] at hM1
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp1 : 1 < p := hp_prime.one_lt
  have hp_dvd_M : p ∣ M := M.minFac_dvd
  have hp_sq : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnp
  have hM_le_m : M ≤ m := by nlinarith
  have hp_le_Q : p ≤ Q := by nlinarith [sq p, sq (Q + 1)]
  have hp_dvd_m : p ∣ m := dvd_trans hp_dvd_M ⟨L, by linarith⟩
  have hp_le_L : p ≤ L := hL_max p hp_dvd_m hp_le_Q
  have hLp_dvd_m : L * p ∣ m := by
    rcases hp_dvd_M with ⟨k, hk⟩
    exact ⟨k, by rw [← hLM, hk, mul_assoc]⟩
  have hLp_gt_Q : Q < L * p := by
    by_contra hle
    push Not at hle
    have hLp_le_L : L * p ≤ L := hL_max (L * p) hLp_dvd_m hle
    nlinarith
  exact ⟨hLp_gt_Q, by nlinarith⟩

/-- **Universal `√Q`-Primality Theorem**:
If `L` is the largest divisor of `m < (Q + 1) ^ 2` with `L ≤ Q`, `1 < m / L`, and `L * L ≤ Q`,
then `m / L` is prime. -/
lemma prime_div_of_max_divisor_sq_le {m Q L : ℕ} (hm : m < (Q + 1) ^ 2)
    (hL_dvd : L ∣ m) (hL_le : L ≤ Q) (hL_max : ∀ d, d ∣ m → d ≤ Q → d ≤ L)
    (hM1 : 1 < m / L) (hsq : L * L ≤ Q) :
    (m / L).Prime := by
  by_contra hnp
  have := (sq_lt_of_not_prime_cofactor hm hL_dvd hL_le hL_max hM1 hnp).2
  omega

/-- **Three-Factor Decomposition of Composite Cofactor**:
If `L` is the largest divisor of `m < (Q + 1) ^ 2` with `L ≤ Q`, and `m / L > 1` is composite,
then setting `p = (m / L).minFac` and `L' = m / (L * p)`, we have `m = L * p * L'` with
`p.Prime`, `Q < L * p`, and `p ≤ L' ∧ L' ≤ L`. -/
lemma three_factor_of_not_prime_cofactor {m Q L : ℕ} (hm : m < (Q + 1) ^ 2)
    (hL_dvd : L ∣ m) (hL_le : L ≤ Q) (hL_max : ∀ d, d ∣ m → d ≤ Q → d ≤ L)
    (hM1 : 1 < m / L) (hnp : ¬ (m / L).Prime) :
    let p := (m / L).minFac
    let L' := (m / L) / p
    m = L * p * L' ∧ p.Prime ∧ Q < L * p ∧ p ≤ L' ∧ L' ≤ L := by
  dsimp only
  set M := m / L
  set p := M.minFac
  set L' := M / p
  obtain ⟨hLp_gt_Q, _⟩ := sq_lt_of_not_prime_cofactor hm hL_dvd hL_le hL_max hM1 hnp
  have hLM : L * M = m := Nat.mul_div_cancel' hL_dvd
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_M : p ∣ M := M.minFac_dvd
  have hpL' : p * L' = M := Nat.mul_div_cancel' hp_dvd_M
  have hp_sq : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnp
  have hm_eq : m = L * p * L' := by rw [← hLM, ← hpL', ← mul_assoc]
  have hp_le_L' : p ≤ L' := by nlinarith [sq p]
  have hL'_dvd_m : L' ∣ m := ⟨L * p, by rw [hm_eq, mul_comm]⟩
  have hL'_le_Q : L' ≤ Q := by nlinarith [sq (Q + 1)]
  have hL'_le_L : L' ≤ L := hL_max L' hL'_dvd_m hL'_le_Q
  exact ⟨hm_eq, hp_prime, hLp_gt_Q, hp_le_L', hL'_le_L⟩

/-- **Ceiling Quotient Principle**:
For any `d ≥ 2` with `24 ≤ (n - 1) / d` and `1 ≤ n`, applying `h_min` to `(n - 1) / d + 1 < n`
produces `u ≤ (n - 1) / d` such that `d * u < n`, `(n - 1) / d + 4 ≤ u + σ 0 u`, and
`d * u + σ 0 (d * u) ≤ n + 2`. -/
lemma ceiling_quotient_witness {n d : ℕ} (hd : 2 ≤ d) (hq24 : 24 ≤ (n - 1) / d)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (h_min : ∀ x, 24 < x → x < n → ∃ u < x, x + 3 ≤ u + (σ 0) u) :
    ∃ u ≤ (n - 1) / d, d * u < n ∧ (n - 1) / d + 4 ≤ u + (σ 0) u ∧
      d * u + (σ 0) (d * u) ≤ n + 2 := by
  have h1 : d * ((n - 1) / d) ≤ n - 1 := Nat.mul_div_le (n - 1) d
  have h2 : 2 * ((n - 1) / d) ≤ d * ((n - 1) / d) := Nat.mul_le_mul_right _ hd
  have hlt : (n - 1) / d + 1 < n := by omega
  obtain ⟨u, hu_lt, hu_wit⟩ := h_min ((n - 1) / d + 1) (by omega) hlt
  have hu_le : u ≤ (n - 1) / d := by omega
  have hdu_le : d * u ≤ d * ((n - 1) / d) := Nat.mul_le_mul_left d hu_le
  have hdu_lt : d * u < n := by omega
  exact ⟨u, hu_le, hdu_lt, by omega, h_all (d * u) hdu_lt⟩

/-- **Minimal Counterexample Reduction**:
If there exists `n > 24` with `⨆ m : Fin n, m + σ 0 m ≤ n + 2`, then there exists a minimal
counterexample `n > 36036000` with `360360 ∣ n`, `∀ m < n, m + σ 0 m ≤ n + 2`, and
`∀ x, 24 < x → x < n → ∃ u < x, x + 3 ≤ u + σ 0 u`. -/
theorem exists_minimal_counterexample
    (hex : ∃ n > 24, ⨆ m : Fin n, (m : ℕ) + (σ 0) (m : ℕ) ≤ n + 2) :
    ∃ n > 36036000, 360360 ∣ n ∧
      (∀ m < n, m + (σ 0) m ≤ n + 2) ∧
      (∀ x, 24 < x → x < n → ∃ u < x, x + 3 ≤ u + (σ 0) u) := by
  classical
  have hex' : ∃ n, 24 < n ∧ ∀ m < n, m + (σ 0) m ≤ n + 2 := by
    rcases hex with ⟨n, hn, hle⟩
    refine ⟨n, hn, fun m hm => ?_⟩
    by_contra hlt
    exact not_iSup_le_of_witness hm (by omega) hle
  let n := Nat.find hex'
  obtain ⟨hn24, h_all⟩ := Nat.find_spec hex'
  have h_min : ∀ x, 24 < x → x < n → ∃ u < x, x + 3 ≤ u + (σ 0) u := by
    intro x hx24 hxn
    have hnot := Nat.find_min hex' hxn
    push Not at hnot
    obtain ⟨u, hux, huw⟩ := hnot hx24
    exact ⟨u, hux, by omega⟩
  have hn36036000 : 36036000 < n := by
    by_contra hle
    obtain ⟨m, hm, hw⟩ := exists_witness_of_le_36036000 hn24 (by omega)
    have := h_all m hm
    omega
  exact ⟨n, hn36036000, dvd_360360_of_no_witness (by omega) h_all, h_all, h_min⟩

/-- If `8 ∣ n` and `¬ 16 ∣ n` (so `4 ∥ n / 2`), and `n > 136`, then `8 ∣ (n / 2 - 4)` and
`n / 2 - 4` is a deterministic witness for `n / 2`: `n / 2 + 4 ≤ (n / 2 - 4) + σ 0 (n / 2 - 4)`. -/
lemma half_sub_four_witness_of_not_dvd_sixteen {n : ℕ} (hn : 136 < n)
    (h8 : 8 ∣ n) (h16 : ¬ 16 ∣ n) :
    8 ∣ (n / 2 - 4) ∧ n / 2 + 4 ≤ (n / 2 - 4) + (σ 0) (n / 2 - 4) := by
  have hdvd8 : 8 ∣ (n / 2 - 4) := by omega
  have htau : 2 * (Nat.divisors 8).card ≤ (Nat.divisors (n / 2 - 4)).card :=
    two_mul_card_divisors_le (by decide : 0 < 8) hdvd8 (by omega)
  have h8tau : (Nat.divisors 8).card = 4 := by decide
  rw [h8tau, ← sigma_zero_eq_card_divisors] at htau
  exact ⟨hdvd8, by omega⟩

/-- If `0 < s < p` and `p` is prime, then `σ 0 (s * p) = 2 * σ 0 s`. -/
lemma sigma_zero_mul_prime_of_lt {s p : ℕ} (hs : 0 < s) (hp : p.Prime) (hlt : s < p) :
    (σ 0) (s * p) = 2 * (σ 0) s := by
  have hndvd : ¬ p ∣ s := fun hdvd => by
    have := Nat.le_of_dvd hs hdvd
    omega
  have hcop : Nat.Coprime s p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hp_tau : (σ 0) p = 2 := by
    rw [sigma_zero_eq_card_divisors, hp.divisors, Finset.card_pair hp.ne_one.symm]
  rw [sigma_zero_mul_of_coprime hcop, hp_tau, mul_comm]

/-- In any counterexample `n > 250500` with `360 ∣ n`, `σ 0 (n / 2 - 10) ≤ 12`. -/
lemma sigma_zero_half_sub_ten_le {n : ℕ} (h360 : 360 ∣ n) (hn : 250500 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (σ 0) (n / 2 - 10) ≤ 12 := by
  rcases prime_cofactor_twenty h360 hn h_all with ⟨_, hp⟩ | ⟨h100, _, hp⟩
  · have heq : n / 2 - 10 = 10 * (n / 20 - 1) := by omega
    rw [heq, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
    have : (σ 0) 10 = 4 := by decide
    omega
  · have heq : n / 2 - 10 = 50 * ((n - 20) / 100) := by omega
    rw [heq, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
    have : (σ 0) 50 = 6 := by decide
    omega

/-- In any counterexample `n > 500` with `144 ∣ n`, `σ 0 (n / 2 - 12) = 12`. -/
lemma sigma_zero_half_sub_twelve_eq {n : ℕ} (h144 : 144 ∣ n) (hn : 500 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (σ 0) (n / 2 - 12) = 12 := by
  have hp : (n / 24 - 1).Prime :=
    prime_div_sub_one_of_dvd_144 h144 (by omega) h_all (by simp)
  have heq : n / 2 - 12 = 12 * (n / 24 - 1) := by omega
  rw [heq, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
  decide

/-- In any counterexample `n > 500` with `32 ∣ n` and `3 ∣ n`, `(n / 16 - 1).Prime` and
`σ 0 (n / 2 - 8) = 8`. -/
lemma sigma_zero_half_sub_eight_eq {n : ℕ} (h32 : 32 ∣ n) (h3 : 3 ∣ n) (hn : 500 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (n / 16 - 1).Prime ∧ (σ 0) (n / 2 - 8) = 8 := by
  have h1 : 1 < n / 16 - 1 := by omega
  have hlt : 16 * (n / 16 - 1) < n := by omega
  have hcop2 : Nat.Coprime 2 (n / 16 - 1) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop16 : Nat.Coprime 16 (n / 16 - 1) := hcop2.pow_left 4
  have hmod3 : (n / 16 - 1) % 3 = 2 ∨ (n / 16 - 1) % 4 = 3 := by left; omega
  have htau : n + 3 ≤ 16 * (n / 16 - 1) + 4 * (σ 0) 16 := by
    rw [sigma_zero_eq_card_divisors]
    have : (Nat.divisors 16).card = 5 := by decide
    omega
  have hp : (n / 16 - 1).Prime := prime_cofactor_of_no_witness h1 hlt hcop16 hmod3 htau h_all
  have heq : n / 2 - 8 = 8 * (n / 16 - 1) := by omega
  refine ⟨hp, ?_⟩
  rw [heq, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
  decide

/-- **Minimal Half-Witness Theorem**:
In any minimal counterexample `n > 36036000` with `8 ∣ n`, there exists a smallest offset
`j₁ ≥ 1` (`j₁ < n / 2`) such that `n / 2 - j₁` is a witness for `n / 2` (`j₁ + 3 ≤ σ 0 (n / 2 - j₁)`),
all `1 ≤ j < j₁` satisfy `σ 0 (n / 2 - j) ≤ j + 2`, `σ 0 (2 * (n / 2 - j₁)) ≤ 2 * j₁ + 2`,
`j₁` is even, and `4 ≤ j₁` (with `j₁ = 4` forced whenever `¬ 16 ∣ n`). -/
theorem exists_minimal_half_witness {n : ℕ} (hn : 36036000 < n) (h360 : 360 ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (h_min : ∀ x, 24 < x → x < n → ∃ u < x, x + 3 ≤ u + (σ 0) u) :
    ∃ j₁, 4 ≤ j₁ ∧ j₁ < n / 2 ∧ 2 ∣ j₁ ∧ j₁ ≠ 10 ∧
      j₁ + 3 ≤ (σ 0) (n / 2 - j₁) ∧
      (∀ j, 1 ≤ j → j < j₁ → (σ 0) (n / 2 - j) ≤ j + 2) ∧
      (σ 0) (2 * (n / 2 - j₁)) ≤ 2 * j₁ + 2 ∧
      (¬ 16 ∣ n → j₁ = 4) ∧
      (16 ∣ n → 8 ≤ j₁ ∧ j₁ ≠ 12) ∧
      (32 ∣ n → 14 ≤ j₁) := by
  classical
  have h8 : 8 ∣ n := dvd_trans (by decide : 8 ∣ 360) h360
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 360) h360
  have h10_le : (σ 0) (n / 2 - 10) ≤ 12 := sigma_zero_half_sub_ten_le h360 (by omega) h_all
  have h12_eq : 16 ∣ n → (σ 0) (n / 2 - 12) = 12 := fun h16 => by
    have h144 : 144 ∣ n := by omega
    exact sigma_zero_half_sub_twelve_eq h144 (by omega) h_all
  have h8_eq : 32 ∣ n → (σ 0) (n / 2 - 8) = 8 := fun h32 =>
    (sigma_zero_half_sub_eight_eq h32 h3 (by omega) h_all).2
  clear h360 h3
  have hex_j : ∃ j, 1 ≤ j ∧ j < n / 2 ∧ j + 3 ≤ (σ 0) (n / 2 - j) := by
    obtain ⟨u, hu_lt, hu_wit⟩ := h_min (n / 2) (by omega) (by omega)
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      subst hu0
      have : (σ 0) 0 = 0 := by decide
      omega
    have hsub : n / 2 - (n / 2 - u) = u := by omega
    refine ⟨n / 2 - u, by omega, by omega, ?_⟩
    rw [hsub]
    omega
  obtain ⟨hj1_ge, hj1_lt, hj1_wit⟩ := Nat.find_spec hex_j
  have hj1_min : ∀ j, 1 ≤ j → j < Nat.find hex_j → (σ 0) (n / 2 - j) ≤ j + 2 := by
    intro j hj_ge hj_lt
    have hnot := Nat.find_min hex_j hj_lt
    push Not at hnot
    have := hnot hj_ge (by omega)
    omega
  generalize Nat.find hex_j = j₁ at hj1_ge hj1_lt hj1_wit hj1_min
  clear hex_j
  have h2u_lt : 2 * (n / 2 - j₁) < n := by omega
  have h2u_all : 2 * (n / 2 - j₁) + (σ 0) (2 * (n / 2 - j₁)) ≤ n + 2 :=
    h_all (2 * (n / 2 - j₁)) h2u_lt
  have h2u_bound : (σ 0) (2 * (n / 2 - j₁)) ≤ 2 * j₁ + 2 := by omega
  have hu_wit' : n / 2 + 3 ≤ (n / 2 - j₁) + (σ 0) (n / 2 - j₁) := by omega
  have hj1_even : 2 ∣ j₁ := by
    by_contra hodd
    have hu_odd : (n / 2 - j₁) % 2 = 1 := by omega
    obtain ⟨m, hm_lt, hm_wit⟩ := odd_half_witness (show 2 ∣ n by omega) (u := n / 2 - j₁)
      (by omega) hu_odd (by omega)
    have := h_all m hm_lt
    omega
  have hj1_ne_2 : j₁ ≠ 2 := by
    intro h2
    have hu_mod4 : (n / 2 - j₁) % 4 = 2 := by omega
    have hj_le6 : n / 2 - (n / 2 - j₁) ≤ 6 := by omega
    obtain ⟨m, hm_lt, hm_wit⟩ := singly_even_half_witness h8 (u := n / 2 - j₁)
      (by omega) hu_mod4 hj_le6 hu_wit'
    have := h_all m hm_lt
    omega
  have hj1_ne_6 : j₁ ≠ 6 := by
    intro h6
    have hu_mod4 : (n / 2 - j₁) % 4 = 2 := by omega
    have hj_le6 : n / 2 - (n / 2 - j₁) ≤ 6 := by omega
    obtain ⟨m, hm_lt, hm_wit⟩ := singly_even_half_witness h8 (u := n / 2 - j₁)
      (by omega) hu_mod4 hj_le6 hu_wit'
    have := h_all m hm_lt
    omega
  have hj1_ge_4 : 4 ≤ j₁ := by omega
  have hj1_eq_4 : ¬ 16 ∣ n → j₁ = 4 := by
    intro h16
    obtain ⟨_, hw4⟩ := half_sub_four_witness_of_not_dvd_sixteen (by omega) h8 h16
    by_contra hne4
    have h4_lt : 4 < j₁ := by omega
    have hmin4 := hj1_min 4 (by omega) h4_lt
    omega
  have hj1_ge_8 : 16 ∣ n → 8 ≤ j₁ ∧ j₁ ≠ 12 := by
    intro h16
    have hj1_ne_4 : j₁ ≠ 4 := by
      intro h4
      have hu_mod8 : (n / 2 - j₁) % 8 = 4 := by omega
      have hj_le4 : n / 2 - (n / 2 - j₁) ≤ 4 := by omega
      obtain ⟨m, hm_lt, hm_wit⟩ := doubly_even_half_witness h16 (u := n / 2 - j₁)
        (by omega) hu_mod8 hj_le4 hu_wit'
      have := h_all m hm_lt
      omega
    have hj1_ne_12 : j₁ ≠ 12 := by
      rintro rfl
      have := h12_eq h16
      omega
    exact ⟨by omega, hj1_ne_12⟩
  have hj1_ne_10 : j₁ ≠ 10 := by
    rintro rfl
    omega
  have hj1_ge_14 : 32 ∣ n → 14 ≤ j₁ := by
    intro h32
    have h16 : 16 ∣ n := dvd_trans (by decide : 16 ∣ 32) h32
    have ⟨hge8, hne12⟩ := hj1_ge_8 h16
    have hj1_ne_8 : j₁ ≠ 8 := by
      rintro rfl
      have := h8_eq h32
      omega
    omega
  exact ⟨j₁, hj1_ge_4, hj1_lt, hj1_even, hj1_ne_10, hj1_wit, hj1_min, h2u_bound, hj1_eq_4,
    hj1_ge_8, hj1_ge_14⟩

/-- **Universal Divisor Count Upper Bound (`2 * τ(L) ≤ L + 2`)**:
Every positive integer `L ≥ 1` satisfies `2 * σ 0 L ≤ L + 2` (since every proper divisor of `L`
lies in `[1, L / 2]`). -/
lemma two_mul_sigma_zero_le_add_two {L : ℕ} (hL : 1 ≤ L) :
    2 * (σ 0) L ≤ L + 2 := by
  rw [sigma_zero_eq_card_divisors]
  have hsub : L.divisors ⊆ insert L (Finset.Icc 1 (L / 2)) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨⟨k, hk⟩, _⟩
    rw [Finset.mem_insert, Finset.mem_Icc]
    by_cases hdL : d = L
    · exact Or.inl hdL
    · right
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have : d = 0 := by omega
        subst this
        omega
      have hk_ge2 : 2 ≤ k := by
        by_contra hk1
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have h2d : 2 * d ≤ L := by nlinarith
      omega
  have hcard : L.divisors.card ≤ (insert L (Finset.Icc 1 (L / 2))).card :=
    Finset.card_le_card hsub
  have hcard_ins : (insert L (Finset.Icc 1 (L / 2))).card ≤ (Finset.Icc 1 (L / 2)).card + 1 :=
    Finset.card_insert_le L (Finset.Icc 1 (L / 2))
  rw [Nat.card_Icc] at hcard_ins
  omega

/-- **Minimality Divisor Forcing Lemma**:
If `j₁ ≥ 1` is the minimal witness offset below `X` (so `∀ 1 ≤ j < j₁, σ 0 (X - j) ≤ j + 2`),
and `L ∣ (X - j₁)` satisfies `L * L < X - j₁` and `j₁ + 3 ≤ 2 * σ 0 L`, then `¬ L ∣ X` and
`j₁ = X % L < L`. -/
lemma not_dvd_and_eq_mod_of_minimal_witness {X j₁ L : ℕ} (hj₁ : 1 ≤ j₁) (hL_pos : 1 ≤ L)
    (hL_dvd : L ∣ (X - j₁)) (hL_sq : L * L < X - j₁)
    (hL_tau : j₁ + 3 ≤ 2 * (σ 0) L)
    (hj₁_min : ∀ j, 1 ≤ j → j < j₁ → (σ 0) (X - j) ≤ j + 2) :
    ¬ L ∣ X ∧ j₁ = X % L ∧ j₁ < L := by
  have hpos_sub : 0 < X - j₁ := by nlinarith
  have hX_gt : j₁ < X := by omega
  have hnot_dvd : ¬ L ∣ X := by
    intro hdvdX
    have hdvd_j1 : L ∣ j₁ := by
      have hsub : j₁ = X - (X - j₁) := by omega
      rw [hsub]
      exact Nat.dvd_sub hdvdX hL_dvd
    have hL_le : L ≤ j₁ := Nat.le_of_dvd (by omega) hdvd_j1
    have h2tau := two_mul_sigma_zero_le_add_two hL_pos
    omega
  have hj0_lt_L : X % L < L := Nat.mod_lt X (by omega)
  have hj0_pos : 1 ≤ X % L := by
    by_contra h0
    have : X % L = 0 := by omega
    exact hnot_dvd (Nat.dvd_of_mod_eq_zero this)
  have hL_dvd_j0 : L ∣ (X - X % L) := by
    refine ⟨X / L, ?_⟩
    have := Nat.div_add_mod X L
    omega
  have hj1_ge_j0 : X % L ≤ j₁ := by
    by_contra hlt
    have hmod_le : X % L ≤ X := Nat.mod_le X L
    have hsub : X % L - j₁ = (X - j₁) - (X - X % L) := by omega
    have hdvd' : L ∣ (X % L - j₁) := by
      rw [hsub]
      exact Nat.dvd_sub hL_dvd hL_dvd_j0
    have hle' : L ≤ X % L - j₁ := Nat.le_of_dvd (by omega) hdvd'
    omega
  have hj1_eq_j0 : j₁ = X % L := by
    by_contra hne
    have hmod_le : X % L ≤ X := Nat.mod_le X L
    have hj0_lt_j1 : X % L < j₁ := by omega
    have htau_j0 : 2 * L.divisors.card ≤ (X - X % L).divisors.card :=
      two_mul_card_divisors_le (by omega) hL_dvd_j0 (by omega)
    rw [← sigma_zero_eq_card_divisors, ← sigma_zero_eq_card_divisors] at htau_j0
    have hmin_j0 := hj₁_min (X % L) hj0_pos hj0_lt_j1
    omega
  exact ⟨hnot_dvd, hj1_eq_j0, by omega⟩

/-- **The `(B + 1)^2` Automatic Primality Theorem**:
If `1 < M < (B + 1) ^ 2` and no prime `p ≤ B` divides `M`, then `M` is prime. -/
lemma prime_of_lt_sq_of_not_dvd {M B : ℕ} (hM : 1 < M) (hlt : M < (B + 1) ^ 2)
    (hnot : ∀ p ≤ B, p.Prime → ¬ p ∣ M) :
    M.Prime := by
  by_contra hnp
  have hsq : M.minFac ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnp
  have hp : M.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : M.minFac ≤ B := by nlinarith
  exact hnot M.minFac hle hp M.minFac_dvd

/-- **Minimality Upper-Bound Lemma for Small Moduli**:
If `j₁` is the minimal witness offset below `X` (`∀ 1 ≤ j < j₁, σ 0 (X - j) ≤ j + 2`), and a
modulus `0 < L` satisfies `L * (L + 1) ≤ X - 1` and `(X - 1) % L + 4 ≤ 2 * (Nat.divisors L).card`,
then `j₁ ≤ (X - 1) % L + 1 ≤ 2 * (Nat.divisors L).card - 3`. -/
lemma le_sub_one_mod_add_one_of_minimal_witness {X j₁ L : ℕ} (hL : 0 < L)
    (hL_sq : L * (L + 1) ≤ X - 1)
    (hrem : (X - 1) % L + 4 ≤ 2 * (Nat.divisors L).card)
    (hj₁_min : ∀ j, 1 ≤ j → j < j₁ → (σ 0) (X - j) ≤ j + 2) :
    j₁ ≤ (X - 1) % L + 1 := by
  by_contra hlt
  have hj_lt_L : (X - 1) % L < L := Nat.mod_lt (X - 1) hL
  have hL_pos2 : 0 < L * (L + 1) := by positivity
  have hdiv : L * ((X - 1) / L) + (X - 1) % L = X - 1 := Nat.div_add_mod (X - 1) L
  have hX_sub : X - ((X - 1) % L + 1) = L * ((X - 1) / L) := by omega
  have hsq : L * L < X - ((X - 1) % L + 1) := by nlinarith
  have hdvd : L ∣ (X - ((X - 1) % L + 1)) := by
    rw [hX_sub]
    exact dvd_mul_right L ((X - 1) / L)
  have htau : 2 * (Nat.divisors L).card ≤ (Nat.divisors (X - ((X - 1) % L + 1))).card :=
    two_mul_card_divisors_le hL hdvd hsq
  rw [← sigma_zero_eq_card_divisors (X - ((X - 1) % L + 1))] at htau
  have hmin := hj₁_min ((X - 1) % L + 1) (by omega) (by omega)
  omega

/-- In any counterexample `n > 262656` with `3 ∣ n`, `7 ∣ n`, `16 ∣ n`, and `¬ 64 ∣ (n - 16)`,
we have `σ 0 (n / 2 - 8) ≤ 10`. -/
lemma sigma_zero_half_sub_eight_le_of_not_dvd_64 {n : ℕ} (h3 : 3 ∣ n) (h7 : 7 ∣ n) (h16 : 16 ∣ n)
    (hn : 262656 < n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (h64 : ¬ 64 ∣ (n - 16)) :
    (σ 0) (n / 2 - 8) ≤ 10 := by
  by_cases h32 : 32 ∣ n
  · have := (sigma_zero_half_sub_eight_eq h32 h3 (by omega) h_all).2
    omega
  · clear h3
    have h1 : 1 < (n - 16) / 32 := by omega
    have hlt : 32 * ((n - 16) / 32) < n := by omega
    have hcop2 : Nat.Coprime 2 ((n - 16) / 32) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop32 : Nat.Coprime 32 ((n - 16) / 32) := hcop2.pow_left 5
    have h32_eq : 32 * ((n - 16) / 32) = n - 16 := by
      clear h64 h7 h_all
      omega
    have hmod7 : ((n - 16) / 32) % 7 = 3 ∨ ((n - 16) / 32) % 7 = 5 ∨ ((n - 16) / 32) % 7 = 6 := by
      left
      clear h64 h16 h32 h_all
      omega
    have htau32 : n + 3 ≤ 32 * ((n - 16) / 32) + 4 * (σ 0) 32 := by
      have h6 : (σ 0) 32 = 6 := by decide
      rw [h6, h32_eq]
      clear h64 h7 h16 h32 hmod7 h_all
      omega
    have hp32 : ((n - 16) / 32).Prime :=
      prime_cofactor_of_mod_seven h1 hlt hcop32 hmod7 htau32 h_all
    clear h64 h7 h16 h32 hmod7 htau32 h_all
    have heq : n / 2 - 8 = 16 * ((n - 16) / 32) := by omega
    have htau : (σ 0) (n / 2 - 8) = 2 * (σ 0) 16 := by
      rw [heq]
      exact sigma_zero_mul_prime_of_lt (by decide) hp32 (by omega)
    have h16_tau : (σ 0) 16 = 5 := by decide
    rw [htau, h16_tau]

/-- **Universal Prime-Cofactor Exclusion for Witnesses**:
If `1 ≤ g ≤ j`, `g < M`, and `j + 3 ≤ σ 0 (g * M)`, then `M` cannot be prime (`¬ M.Prime`). -/
lemma not_prime_cofactor_of_witness {g j M : ℕ} (hg : 1 ≤ g) (hgj : g ≤ j) (hlt : g < M)
    (hwit : j + 3 ≤ (σ 0) (g * M)) :
    ¬ M.Prime := by
  intro hp
  have htau : (σ 0) (g * M) = 2 * (σ 0) g := sigma_zero_mul_prime_of_lt hg hp hlt
  have hle : 2 * (σ 0) g ≤ g + 2 := two_mul_sigma_zero_le_add_two hg
  omega

/-- If `2520 ∣ n`, `16 ∣ n`, `n > 36036000`, and `¬ 64 ∣ (n - 16)`, then any minimal half-witness
`j₁` from `exists_minimal_half_witness` satisfies `14 ≤ j₁`. -/
lemma fourteen_le_of_not_dvd_64 {n j₁ : ℕ} (hn : 36036000 < n) (h2520 : 2520 ∣ n) (h16 : 16 ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (h64 : ¬ 64 ∣ (n - 16))
    (hj1_even : 2 ∣ j₁) (hj1_8 : 8 ≤ j₁) (hj1_10 : j₁ ≠ 10) (hj1_12 : j₁ ≠ 12)
    (hj1_wit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁)) :
    14 ≤ j₁ := by
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 2520) h2520
  have h7 : 7 ∣ n := dvd_trans (by decide : 7 ∣ 2520) h2520
  have h8_le := sigma_zero_half_sub_eight_le_of_not_dvd_64 h3 h7 h16 (by omega) h_all h64
  have hj1_ne8 : j₁ ≠ 8 := by
    intro rfl
    omega
  omega

end Erdos647
