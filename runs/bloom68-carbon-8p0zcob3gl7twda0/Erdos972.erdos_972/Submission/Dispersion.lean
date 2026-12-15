import Submission.TypeSums
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Reciprocal Congruence Counting and Mean Value Estimates for Dispersion

This module proves the core finite-field / modular dispersion tools needed for Type II sums:
1. **Cilleruelo–Garaev Reciprocal Congruence Bound** (`card_inv_linear_cong_le` and
   `sum_card_inv_sub_inv_cong_le`, adapting Kerr–Shparlinski–Wu–Xi Lemma 4.3 / Cilleruelo–Garaev):
   For any modulus `q ≥ 2`, `gcd(a, q) = 1`, `λ : ℤ`, and scales `K, N ≥ 1`, Dirichlet's
   pigeonhole theorem (`Real.exists_nat_abs_mul_sub_round_le`) reduces modular reciprocal-linear
   relations `k * (λ - a * n) ≡ 1 (mod q)` to bounded divisor equations `k * (t - n * u) = b + q * r`
   (`0 < b < q`), completely avoiding algebraic-geometry Weil bounds on Kloosterman sums.
2. **Discrete Cauchy–Schwarz Dispersion Inequality** (`sq_sum_mul_le_sum_sq_mul_sum_sq` &
   `bilinear_dispersion_step`): Elementary L² outer-dispersion reduction separating outer sieve
   weights from inner discrete-minus-continuous correlation kernels.
-/

open scoped BigOperators

namespace Erdos972

noncomputable section

/-
### Part 1: Cilleruelo–Garaev Reciprocal-Linear Congruence Counting (`2204.05038` Lemma 4.3)
-/

/-- Divisor multiplicity bound at a single nonzero integer `m ≠ 0`: the number of pairs
`(k, d) ∈ [1, K] × [-M, M]` with `k * d = m` is at most `(Nat.divisors m.natAbs).card`. -/
lemma card_mul_eq_int_le_divisors {K M : ℕ} {m : ℤ} (hm : m ≠ 0) :
    (((Finset.Icc 1 K) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))).filter
      (fun p : ℕ × ℤ ↦ (p.1 : ℤ) * p.2 = m)).card ≤ (m.natAbs.divisors).card := by
  classical
  set S := ((Finset.Icc 1 K) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))).filter
    (fun p : ℕ × ℤ ↦ (p.1 : ℤ) * p.2 = m)
  have hmaps : (S : Set (ℕ × ℤ)).MapsTo Prod.fst (m.natAbs.divisors : Set ℕ) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hmul⟩
    have hk_pos : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp_prod).1).1
    have hdvd_int : (p.1 : ℤ) ∣ m := ⟨p.2, hmul.symm⟩
    have hdvd_nat : p.1 ∣ m.natAbs := Int.natCast_dvd.mp hdvd_int
    exact Nat.mem_divisors.mpr ⟨hdvd_nat, Int.natAbs_ne_zero.mpr hm⟩
  have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)) := by
    intro p₁ hp₁ p₂ hp₂ hfst
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_prod, hmul₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨_, hmul₂⟩
    have hk₁_pos : 1 ≤ p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁_prod).1).1
    have hk₁_ne : (p₁.1 : ℤ) ≠ 0 := by omega
    have heq2 : p₁.2 = p₂.2 := by
      apply mul_left_cancel₀ hk₁_ne
      calc
        (p₁.1 : ℤ) * p₁.2 = m := hmul₁
        _ = (p₂.1 : ℤ) * p₂.2 := hmul₂.symm
        _ = (p₁.1 : ℤ) * p₂.2 := by rw [hfst]
    exact Prod.ext hfst heq2
  exact Finset.card_le_card_of_injOn Prod.fst hmaps hinj

/-- **Cilleruelo–Garaev Pointwise Reciprocal-Linear Bound**:
Let `q ≥ 2`, `K, N, T ≥ 1`, and `lam : ℤ`. Consider pairs `(k, n) ∈ [1, K] × [1, 2 * N]` such that
`q ∣ (k * (lam - n) - 1)`. Using Dirichlet's pigeonhole principle at parameter `U₀ ≥ 1`
(so `1 ≤ u ≤ U₀` and `|u * (lam / q) - m| ≤ 1 / (U₀ + 1)`), every solution satisfies
`k * (t - n * u) = b + q * r` for a fixed nonzero residue `1 ≤ b < q` (whenever `gcd(u, q) = 1` or
more generally `q ∤ u` — in fact for ANY `k * (lam - n) ≡ 1 (mod q)`, multiplying by `u` gives
`k * (t - n * u) ≡ u (mod q)`, which is nonzero whenever `q ∤ u`!).
When `U₀ < q`, `1 ≤ u ≤ U₀ < q` AUTOMATICALLY satisfies `q ∤ u` for ALL `q` (even composite `q`!),
so `b := u % q ∈ [1, q - 1]` is ALWAYS nonzero! -/
theorem card_inv_shift_cong_le {q K N U₀ : ℕ} (hq : 2 ≤ q) (hU₀_pos : 0 < U₀) (hU₀_lt : U₀ < q)
    (lam : ℤ) :
    ∃ (b : ℕ) (R : ℕ),
      1 ≤ b ∧ b < q ∧
      R ≤ K * (q / (U₀ + 1) + 1 + 2 * N * U₀) / q + 1 ∧
      (((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 (2 * N))).filter
        (fun p : ℕ × ℕ ↦ (q : ℤ) ∣ ((p.1 : ℤ) * (lam - (p.2 : ℤ)) - 1))).card ≤
        ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          (((b : ℤ) + (q : ℤ) * r).natAbs.divisors).card := by
  classical
  have hq_posR : (0 : ℝ) < (q : ℝ) := by positivity
  -- Apply Dirichlet pigeonhole `Real.exists_nat_abs_mul_sub_round_le` to `ξ = lam / q` with `U₀`
  obtain ⟨u, hu_pos, hu_le, hdir⟩ :=
    Real.exists_nat_abs_mul_sub_round_le ((lam : ℝ) / (q : ℝ)) hU₀_pos
  set m : ℤ := round ((u : ℝ) * ((lam : ℝ) / (q : ℝ)))
  set t : ℤ := (u : ℤ) * lam - (q : ℤ) * m
  -- Bound `|t| ≤ q / (U₀ + 1) + 1`
  have ht_real : |(t : ℝ)| ≤ (q : ℝ) / ((U₀ : ℝ) + 1) := by
    have heq : (t : ℝ) = (q : ℝ) * ((u : ℝ) * ((lam : ℝ) / (q : ℝ)) - (m : ℝ)) := by
      dsimp only [t, m]
      push_cast
      field_simp
    rw [heq, abs_mul, abs_of_pos hq_posR]
    have hd : |(u : ℝ) * ((lam : ℝ) / (q : ℝ)) - (m : ℝ)| ≤ 1 / ((U₀ : ℝ) + 1) := by
      simpa [m] using hdir
    calc
      (q : ℝ) * |(u : ℝ) * ((lam : ℝ) / (q : ℝ)) - (m : ℝ)|
        ≤ (q : ℝ) * (1 / ((U₀ : ℝ) + 1)) := by gcongr
      _ = (q : ℝ) / ((U₀ : ℝ) + 1) := by ring
  set T_bound : ℕ := q / (U₀ + 1) + 1
  have ht_natAbs : t.natAbs ≤ T_bound := by
    have hdiv_le : (q : ℝ) / ((U₀ : ℝ) + 1) < ((q / (U₀ + 1) + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have hmod := Nat.div_add_mod q (U₀ + 1)
      have hlt := Nat.mod_lt q (by omega : 0 < U₀ + 1)
      have hnat : q < (q / (U₀ + 1) + 1) * (U₀ + 1) := by nlinarith
      have hR : (q : ℝ) < (((q / (U₀ + 1) + 1) * (U₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR ⊢
      linarith
    have habsR : ((t.natAbs : ℕ) : ℝ) < (T_bound : ℝ) := by
      have h1 : ((t.natAbs : ℕ) : ℝ) = |(t : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    exact le_of_lt (by exact_mod_cast habsR)
  -- Since `1 ≤ u ≤ U₀ < q`, `b := u` itself satisfies `1 ≤ b < q`!
  set b : ℕ := u
  have hb1 : 1 ≤ b := hu_pos
  have hbq : b < q := lt_of_le_of_lt hu_le hU₀_lt
  set M_lin : ℕ := T_bound + 2 * N * U₀
  set R : ℕ := K * M_lin / q + 1
  refine ⟨b, R, hb1, hbq, le_rfl, ?_⟩
  set S := ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 (2 * N))).filter
    (fun p : ℕ × ℕ ↦ (q : ℤ) ∣ ((p.1 : ℤ) * (lam - (p.2 : ℤ)) - 1))
  -- Map each `(k, n) ∈ S` to its quotient `r : ℤ` in `k * (t - n * u) = b + q * r`
  let rOf : ℕ × ℕ → ℤ := fun p ↦ ((p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ)) - (b : ℤ)) / (q : ℤ)
  have hrel : ∀ p ∈ S, (p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ)) = (b : ℤ) + (q : ℤ) * rOf p := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨c, hc⟩
    have hdvd : (q : ℤ) ∣ ((p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ)) - (b : ℤ)) := by
      refine ⟨(u : ℤ) * c - (p.1 : ℤ) * m, ?_⟩
      dsimp only [t, b]
      linear_combination (u : ℤ) * hc
    have hmul_div := Int.ediv_mul_cancel hdvd
    dsimp only [rOf]
    linarith
  have hlin_abs : ∀ p ∈ S, |t - (p.2 : ℤ) * (u : ℤ)| ≤ (M_lin : ℤ) := by
    intro p hp
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨_, hnI⟩
    rcases Finset.mem_Icc.mp hnI with ⟨_, hnN⟩
    have ht_le : |t| ≤ (T_bound : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast ht_natAbs
    have hnu_le : |(p.2 : ℤ) * (u : ℤ)| ≤ 2 * (N : ℤ) * (U₀ : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h1 : p.2 * u ≤ (2 * N) * U₀ := Nat.mul_le_mul hnN hu_le
      have h2 : ((p.2 * u : ℕ) : ℤ) ≤ (((2 * N) * U₀ : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have htri : |t - (p.2 : ℤ) * (u : ℤ)| ≤ |t| + |(p.2 : ℤ) * (u : ℤ)| := by
      calc
        |t - (p.2 : ℤ) * (u : ℤ)| = |t + -((p.2 : ℤ) * (u : ℤ))| := by rw [sub_eq_add_neg]
        _ ≤ |t| + |-((p.2 : ℤ) * (u : ℤ))| := abs_add_le _ _
        _ = |t| + |(p.2 : ℤ) * (u : ℤ)| := by rw [abs_neg]
    dsimp only [M_lin]
    push_cast
    linarith
  have hr_mem : ∀ p ∈ S, rOf p ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
    intro p hp
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hkI, _⟩
    rcases Finset.mem_Icc.mp hkI with ⟨_, hkK⟩
    have hlin_p := hlin_abs p hp
    have hprod_abs : |(p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ))| ≤ (K : ℤ) * (M_lin : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hkZ : (p.1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hkK
      exact mul_le_mul hkZ hlin_p (abs_nonneg _) (by positivity)
    have heq := hrel p hp
    have hqr_abs : |(q : ℤ) * rOf p| ≤ ((K * M_lin + q : ℕ) : ℤ) := by
      have hsub : (q : ℤ) * rOf p = (p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ)) - (b : ℤ) := by linarith
      rw [hsub]
      have htri : |(p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ)) - (b : ℤ)| ≤
          |(p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ))| + |(b : ℤ)| := by
        calc
          |(p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ)) - (b : ℤ)| =
              |(p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ)) + -(b : ℤ)| := by rw [sub_eq_add_neg]
          _ ≤ |(p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ))| + |-(b : ℤ)| := abs_add_le _ _
          _ = |(p.1 : ℤ) * (t - (p.2 : ℤ) * (u : ℤ))| + |(b : ℤ)| := by rw [abs_neg]
      have hb_abs : |(b : ℤ)| ≤ (q : ℤ) := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hbq.le
      push_cast
      linarith
    have hr_abs : |rOf p| ≤ (R : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (q : ℤ))] at hqr_abs
      have hr_nat : (rOf p).natAbs * q ≤ K * M_lin + q := by
        have h1 : ((q : ℤ) * ((rOf p).natAbs : ℤ)) ≤ ((K * M_lin + q : ℕ) : ℤ) := by
          rwa [← Int.abs_eq_natAbs]
        have h2 : q * (rOf p).natAbs ≤ K * M_lin + q := by exact_mod_cast h1
        linarith
      have hr_div : (rOf p).natAbs ≤ (K * M_lin + q) / q :=
        Nat.le_div_iff_mul_le (by omega : 0 < q) |>.mpr hr_nat
      have hdiv_eq : (K * M_lin + q) / q = R := by
        dsimp only [R]
        exact Nat.add_div_right (K * M_lin) (by omega : 0 < q)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (hdiv_eq ▸ hr_div)
    exact Finset.mem_Icc.mpr (abs_le.mp hr_abs)
  -- Fiberwise count over `r ∈ [-R, R]`
  have hfiber_sum :
      S.card = ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (S.filter (fun p ↦ rOf p = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hp ↦ ⟨rOf p, hr_mem p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2]
  rw [hfiber_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hne0 : (b : ℤ) + (q : ℤ) * r ≠ 0 := by
    intro hzero
    have hdvd : (q : ℤ) ∣ (b : ℤ) := ⟨-r, by linarith⟩
    have hdvd_nat : q ∣ b := Int.natCast_dvd_natCast.mp hdvd
    have hge : q ≤ b := Nat.le_of_dvd (by omega) hdvd_nat
    omega
  -- Inject fiber into `((Icc 1 K) ×ˢ (Icc (-M_lin) M_lin)).filter (k * d = b + q * r)`
  let φ : ℕ × ℕ → ℕ × ℤ := fun p ↦ (p.1, t - (p.2 : ℤ) * (u : ℤ))
  have hmaps : ((S.filter (fun p ↦ rOf p = r)) : Set (ℕ × ℕ)).MapsTo φ
      ((((Finset.Icc 1 K) ×ˢ (Finset.Icc (-(M_lin : ℤ)) (M_lin : ℤ))).filter
        (fun x : ℕ × ℤ ↦ (x.1 : ℤ) * x.2 = (b : ℤ) + (q : ℤ) * r)) : Set (ℕ × ℤ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hr_eq⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hpS).1 with ⟨hkI, _⟩
    have hlin_p := hlin_abs p hpS
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hkI, Finset.mem_Icc.mpr (abs_le.mp hlin_p)⟩, ?_⟩
    dsimp only [φ]
    rw [hrel p hpS, hr_eq]
  have hinj : Set.InjOn φ ((S.filter (fun p ↦ rOf p = r)) : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
    have h2 : t - (p₁.2 : ℤ) * (u : ℤ) = t - (p₂.2 : ℤ) * (u : ℤ) := (Prod.mk.inj heq).2
    have hu_ne : (u : ℤ) ≠ 0 := by omega
    have hn_eq_Z : (p₁.2 : ℤ) = (p₂.2 : ℤ) := mul_right_cancel₀ hu_ne (by linarith)
    exact Prod.ext h1 (Int.ofNat.inj hn_eq_Z)
  exact (Finset.card_le_card_of_injOn φ hmaps hinj).trans (card_mul_eq_int_le_divisors hne0)

/-- Elementary Dirichlet hyperbola / square-root reflection bound on `(n.divisors).card`:
for every `n ≥ 1`, every divisor `d ∣ n` either satisfies `d ≤ n.sqrt` or its complementary divisor
`n / d` satisfies `n / d ≤ n.sqrt`, hence
`(n.divisors).card ≤ 2 * ((Finset.Icc 1 n.sqrt).filter (fun d ↦ d ∣ n)).card`. -/
lemma card_divisors_le_two_mul_card_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors).card ≤ 2 * ((Finset.Icc 1 n.sqrt).filter (fun d ↦ d ∣ n)).card := by
  classical
  set S_low := (n.divisors).filter (fun d ↦ d ≤ n.sqrt)
  set S_high := (n.divisors).filter (fun d ↦ ¬ d ≤ n.sqrt)
  set T := (Finset.Icc 1 n.sqrt).filter (fun d ↦ d ∣ n)
  have hsplit : (n.divisors).card = S_low.card + S_high.card :=
    (Finset.card_filter_add_card_filter_not (fun d ↦ d ≤ n.sqrt)).symm
  have hlow : S_low.card ≤ T.card := by
    refine Finset.card_le_card fun d hd ↦ ?_
    rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_le⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, (Nat.mem_divisors.mp hd_div).1⟩
  have hhigh : S_high.card ≤ T.card := by
    have hmaps : (S_high : Set ℕ).MapsTo (fun d ↦ n / d) (T : Set ℕ) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_gt⟩
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hq_pos : 1 ≤ n / d := by
        rcases eq_or_ne (n / d) 0 with h0 | hne
        · exfalso; rw [h0, mul_zero] at hmul; omega
        · exact Nat.pos_of_ne_zero hne
      have hq_le : n / d ≤ n.sqrt := by
        by_contra hgt
        have h1 : n.sqrt + 1 ≤ d := by omega
        have h2 : n.sqrt + 1 ≤ n / d := by omega
        have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
        have hge : (n.sqrt + 1) * (n.sqrt + 1) ≤ d * (n / d) := Nat.mul_le_mul h1 h2
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, ⟨d, by linarith⟩⟩
    have hinj : Set.InjOn (fun d ↦ n / d) (S_high : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have hdvd₁ : d₁ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
      have hdvd₂ : d₂ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
      have hm₁ : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hdvd₁
      have hm₂ : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hdvd₂
      have hq_pos : 0 < n / d₁ := by
        rcases eq_or_ne (n / d₁) 0 with h0 | hne
        · exfalso; rw [h0, mul_zero] at hm₁; omega
        · exact Nat.pos_of_ne_zero hne
      rw [← heq] at hm₂
      exact Nat.eq_of_mul_eq_mul_right hq_pos (hm₁.trans hm₂.symm)
    exact Finset.card_le_card_of_injOn (fun d ↦ n / d) hmaps hinj
  omega

/-
### Part 2: Outer Cauchy–Schwarz Dispersion Inequality
-/

/-- Real Cauchy–Schwarz inequality in outer-dispersion form:
`(∑ v ∈ V, f v * g v) ^ 2 ≤ (∑ v ∈ V, f v ^ 2) * (∑ v ∈ V, g v ^ 2)`. -/
lemma sq_sum_mul_le_sum_sq_mul_sum_sq {ι : Type*} (V : Finset ι) (f g : ι → ℝ) :
    (∑ v ∈ V, f v * g v) ^ 2 ≤ (∑ v ∈ V, f v ^ 2) * (∑ v ∈ V, g v ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq V f g

/-- Weighted outer-dispersion step: if `0 ≤ W v` on `V` and `1 ≤ W v` on `V₀ ⊆ V`, then
`(∑ v ∈ V₀, f v * g v) ^ 2 ≤ (∑ v ∈ V₀, f v ^ 2) * (∑ v ∈ V, W v * g v ^ 2)`. -/
theorem bilinear_dispersion_step {ι : Type*} [DecidableEq ι] {V₀ V : Finset ι} (hsub : V₀ ⊆ V)
    (f g W : ι → ℝ) (hW_nn : ∀ v ∈ V, 0 ≤ W v) (hW_one : ∀ v ∈ V₀, 1 ≤ W v) :
    (∑ v ∈ V₀, f v * g v) ^ 2 ≤ (∑ v ∈ V₀, f v ^ 2) * (∑ v ∈ V, W v * g v ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq V₀ f g
  have hdom : ∑ v ∈ V₀, g v ^ 2 ≤ ∑ v ∈ V, W v * g v ^ 2 := by
    calc
      ∑ v ∈ V₀, g v ^ 2 ≤ ∑ v ∈ V₀, W v * g v ^ 2 := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have h1 := hW_one v hv
        nlinarith [sq_nonneg (g v)]
      _ ≤ ∑ v ∈ V, W v * g v ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ ↦ ?_
        exact mul_nonneg (hW_nn v hv) (sq_nonneg (g v))
  have hf_nn : 0 ≤ ∑ v ∈ V₀, f v ^ 2 := Finset.sum_nonneg fun v _ ↦ sq_nonneg (f v)
  exact hcs.trans (mul_le_mul_of_nonneg_left hdom hf_nn)

end

end Erdos972
