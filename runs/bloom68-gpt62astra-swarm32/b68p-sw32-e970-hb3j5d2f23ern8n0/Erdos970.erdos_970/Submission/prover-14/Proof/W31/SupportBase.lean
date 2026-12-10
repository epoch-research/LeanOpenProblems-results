import Submission.Proof.W31.PassState
import Submission.Proof.Work31.Mertens

/-!
# A squarefree smooth-support bound for the moving base

This is a count of ordinary natural numbers, not of paths. Its input is the second
moment on the *positive* interval `(0,N]`; in particular there is no extra multiple
at zero in any term of the lcm sum. Both size and smoothness cutoffs can be real.
-/

namespace Pass31

open Finset Real
open scoped ArithmeticFunction

/-- The logarithmic mass of the divisors of `n` belonging to the prime set `P`. -/
noncomputable def primeLogMass (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P with p ∣ n, log p

/-- Exact square expansion, with the integer quotient counting the common multiples.
The identity itself does not require primality. -/
theorem sum_primeLogMass_sq_eq (N : ℕ) (P : Finset ℕ) :
    ∑ n ∈ Ioc 0 N, primeLogMass P n ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, ((N / Nat.lcm p q : ℕ) : ℝ) * (log p * log q) := by
  have hexp (n : ℕ) : primeLogMass P n ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, if Nat.lcm p q ∣ n then log p * log q else 0 := by
    rw [primeLogMass, pow_two, sum_mul_sum]
    simp_rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p ∣ n <;> simp [Nat.lcm_dvd_iff, hp]
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ p ∈ P, ∑ q ∈ P,
          if Nat.lcm p q ∣ n then log p * log q else 0 := sum_congr rfl (fun n _ ↦ hexp n)
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Ioc 0 N,
          if Nat.lcm p q ∣ n then log p * log q else 0 := by
          rw [sum_comm]; exact sum_congr rfl (fun _ _ ↦ sum_comm)
    _ = _ := by
          apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _
          rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

/-- Real-cutoff version: the common-multiple count is exactly `⌊Y / lcm p q⌋₊`. -/
theorem sum_primeLogMass_sq_eq_floor (Y : ℝ) (P : Finset ℕ) :
    ∑ n ∈ Ioc 0 ⌊Y⌋₊, primeLogMass P n ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (⌊Y / (Nat.lcm p q : ℝ)⌋₊ : ℝ) * (log p * log q) := by
  simpa only [Nat.floor_div_natCast] using sum_primeLogMass_sq_eq ⌊Y⌋₊ P

/-- Off the diagonal, distinct primes have lcm `p*q`. On the diagonal use `p`
instead, incurring at most one extra prime sum. -/
theorem sum_primeLogMass_sq_le (N : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ Ioc 0 N, primeLogMass P n ^ 2 ≤
      (N : ℝ) * ((∑ p ∈ P, log p / p)^2 + ∑ p ∈ P, (log p)^2 / p) := by
  rw [sum_primeLogMass_sq_eq]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((N : ℝ) * (log p / p) * (log q / q) +
          if q = p then (N : ℝ) * ((log p)^2 / p) else 0) := by
          apply sum_le_sum; intro p hp; apply sum_le_sum; intro q hq
          have hf := mul_le_mul_of_nonneg_right
            (Nat.cast_div_le (α := ℝ) (m := N) (n := Nat.lcm p q))
            (mul_nonneg (log_natCast_nonneg p) (log_natCast_nonneg q))
          apply hf.trans
          by_cases he : q = p
          · subst q
            rw [Nat.lcm_self, if_pos rfl]
            calc
              _ = (N : ℝ) * ((log p)^2 / p) := by ring
              _ ≤ _ := le_add_of_nonneg_left (by positivity [log_natCast_nonneg p])
          · rw [((Nat.coprime_primes (hP p hp) (hP q hq)).mpr (Ne.symm he)).lcm_eq_mul,
                Nat.cast_mul, if_neg he, add_zero]
            exact le_of_eq (by ring)
    _ = ∑ p ∈ P, ((N : ℝ) * (log p / p) * (∑ q ∈ P, log q / q) +
          (N : ℝ) * ((log p)^2 / p)) := by
          apply sum_congr rfl; intro p hp
          rw [sum_add_distrib, ← mul_sum]
          simp [hp]
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]; ring

/-- Squaring the truncated divisor mass costs only two logarithms of the prime cutoff,
uniformly even in a restricted prime set. -/
theorem exists_primeLogMass_sq_bound : ∃ K > (0 : ℝ), ∀ {z : ℝ}, 2 ≤ z →
    ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) → ∀ N : ℕ,
      ∑ n ∈ Ioc 0 N, primeLogMass P n ^ 2 ≤ K * N * (1 + log z)^2 := by
  obtain ⟨C, hC, hM⟩ := Erdos970.Mertens31.mertensEstimate
  refine ⟨(1 + C)^2 + (1 + C), by positivity, ?_⟩
  intro z hz P hP N
  have hz0 : 0 ≤ z := by linarith
  have hlz : 0 ≤ log z := log_nonneg (by linarith)
  have hn : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz)
  have hlog : log (⌊z⌋₊ : ℝ) ≤ log z :=
    log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hn) (Nat.floor_le hz0)
  let M : ℝ := ∑ p ∈ P, log p / p
  have hM0 : 0 ≤ M := sum_nonneg fun p _ ↦ div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hm : M ≤ (1 + C) * (1 + log z) := calc
    M = ∑ p ∈ P, Λ p / (p : ℝ) := sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hP p hp).1]
    _ ≤ Erdos970.Mertens31.mertensPartialSum ⌊z⌋₊ := by
      apply sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_Icc.mpr
        ⟨(hP p hp).1.one_le, Nat.le_floor (hP p hp).2⟩)
      exact fun p _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg p)
    _ ≤ _ := by nlinarith only [(abs_le.mp (hM hn)).2, hlog, mul_nonneg hC.le hlz]
  have hd : ∑ p ∈ P, (log p)^2 / p ≤ (1 + log z) * M := by
    dsimp only [M]; rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have hl := log_le_log (by exact_mod_cast (hP p hp).1.pos) (hP p hp).2
    calc
      _ = log p * (log p / p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hl])
        (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
  calc
    _ ≤ (N : ℝ) * (M ^ 2 + ∑ p ∈ P, (log p)^2 / p) :=
        sum_primeLogMass_sq_le N fun p hp ↦ (hP p hp).1
    _ ≤ N * (((1 + C) * (1 + log z))^2 + (1 + log z) * ((1 + C) * (1 + log z))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact add_le_add (pow_le_pow_left₀ hM0 hm 2) (hd.trans
          (mul_le_mul_of_nonneg_left hm (by linarith only [hlz])))
    _ = _ := by ring

/-- On squarefree `n` containing no primes outside `P`, none of `log n` is missed. -/
theorem primeLogMass_eq_log {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) : primeLogMass P n = log n := by
  have he : P.filter (· ∣ n) = n.primeFactors := by
    ext p
    exact ⟨fun h ↦ Nat.mem_primeFactors.mpr
      ⟨hP _ (mem_filter.mp h).1, (mem_filter.mp h).2, hn.ne_zero⟩,
      fun h ↦ mem_filter.mpr ⟨hsub h, (Nat.mem_primeFactors.mp h).2.1⟩⟩
  rw [primeLogMass, he, ← log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

/-- Positive squarefree naturals `n ≤ Y` all of whose prime factors are `≤ z`.
Both endpoint inequalities are inclusive; in particular `1` is counted for `1 ≤ Y`. -/
noncomputable def smoothSupport (Y z : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊Y⌋₊).filter fun n ↦ Squarefree n ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ z

@[simp] theorem mem_smoothSupport {Y z : ℝ} {n : ℕ} :
    n ∈ smoothSupport Y z ↔ (n : ℝ) ≤ Y ∧ Squarefree n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z := by
  rw [smoothSupport, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hn⟩, hsf, hsm⟩
    exact ⟨(Nat.le_floor_iff' h0.ne').mp hn, hsf, fun p hp hpn ↦
      hsm p (hp.mem_primeFactors hpn h0.ne')⟩
  · rintro ⟨hn, hsf, hsm⟩
    exact ⟨⟨Nat.pos_of_ne_zero hsf.ne_zero, Nat.le_floor hn⟩, hsf,
      fun p hp ↦ hsm p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1⟩

/-- A uniform estimate for the small end `n ≤ √Y`. -/
private theorem sqrt_mul_one_add_log_sq_le {Y : ℝ} (hY : 1 ≤ Y) :
    √Y * (1 + log Y)^2 ≤ 16 * Y := by
  have hy := zero_lt_one.trans_le hY
  have hl := log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr hy))
  rw [log_sqrt (sqrt_nonneg _), log_sqrt hy.le] at hl
  have h : 1 + log Y ≤ 4 * √(√Y) := by linarith only [hl]
  calc
    _ ≤ √Y * (4 * √(√Y))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [log_nonneg hY]) h 2) (sqrt_nonneg _)
    _ = 16 * Y := by
      rw [mul_pow, sq_sqrt (sqrt_nonneg _)]
      nlinarith only [sq_sqrt hy.le]

/-- Uniform squarefree smooth-number bound, with real cutoffs and an absolute constant.
In fact the size cutoff need only satisfy `1 ≤ Y`. -/
theorem exists_smoothSupport_bound : ∃ C > (0 : ℝ), ∀ {Y z : ℝ}, 1 ≤ Y → 2 ≤ z →
    ((smoothSupport Y z).card : ℝ) ≤ C * Y * ((1 + log z) / (1 + log Y))^2 := by
  obtain ⟨K, hK, hmoment⟩ := exists_primeLogMass_sq_bound
  refine ⟨8 * K + 18, by positivity, ?_⟩
  intro Y z hY hz
  have hy := zero_lt_one.trans_le hY
  have hly := log_nonneg hY
  have hlz : 0 ≤ log z := log_nonneg (by linarith)
  have hzn : 1 ≤ (1 + log z)^2 := one_le_pow₀ (by linarith)
  let P := Nat.primesLE ⌊z⌋₊
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p : ℝ) ≤ z := by
    obtain ⟨h1, h2⟩ := Nat.mem_primesLE.mp hp
    exact ⟨h2, (Nat.le_floor_iff' h2.ne_zero).mp h1⟩
  let small := Ioc 0 ⌊√Y⌋₊
  let large := smoothSupport Y z \ small
  have hlarge : large ⊆ Ioc 0 ⌊Y⌋₊ := fun _ hn ↦ (mem_filter.mp (mem_sdiff.mp hn).1).1
  have hpoint (n : ℕ) (hn : n ∈ large) : (1 + log Y)^2 ≤ 2 + 8 * primeLogMass P n ^ 2 := by
    obtain ⟨hnS, hns⟩ := mem_sdiff.mp hn
    obtain ⟨_, hsf, hsm⟩ := mem_smoothSupport.mp hnS
    have hsqrt : √Y < (n : ℝ) := lt_of_not_ge fun h ↦
      hns (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hsf.ne_zero, Nat.le_floor h⟩)
    have hle := log_le_log (sqrt_pos.mpr hy) hsqrt.le
    rw [log_sqrt hy.le] at hle
    rw [primeLogMass_eq_log (fun p hp ↦ (hP p hp).1) hsf (fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (hsm p (Nat.prime_of_mem_primeFactors hp) (Nat.mem_primeFactors.mp hp).2.1),
        Nat.prime_of_mem_primeFactors hp⟩)]
    have hs := pow_le_pow_left₀ hly (show log Y ≤ 2 * log n by linarith only [hle]) 2
    nlinarith only [hs, sq_nonneg (log Y - 1)]
  have hncard : (large.card : ℝ) ≤ Y := by
    have hc := card_le_card hlarge
    simp only [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hy.le)
  have hlargeSum : ∑ n ∈ large, primeLogMass P n ^ 2 ≤ K * Y * (1 + log z)^2 := calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊Y⌋₊, primeLogMass P n ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hlarge fun _ _ _ ↦ sq_nonneg _
    _ ≤ _ := (hmoment hz hP ⌊Y⌋₊).trans (by gcongr; exact Nat.floor_le hy.le)
  have hbig : (large.card : ℝ) * (1 + log Y)^2 ≤
      2 * Y + 8 * (K * Y * (1 + log z)^2) := calc
    _ = ∑ _n ∈ large, (1 + log Y)^2 := by simp
    _ ≤ ∑ n ∈ large, (2 + 8 * primeLogMass P n ^ 2) := sum_le_sum hpoint
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      linarith only [hncard, hlargeSum]
  have hsmall : (small.card : ℝ) ≤ √Y := by simpa [small] using Nat.floor_le (sqrt_nonneg Y)
  have hsplit : ((smoothSupport Y z).card : ℝ) ≤ large.card + (small.card : ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := smoothSupport Y z) (t := small))
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (by linarith only [hly]) 2)]
  calc
    _ ≤ ((large.card : ℝ) + small.card) * (1 + log Y)^2 :=
      mul_le_mul_of_nonneg_right hsplit (sq_nonneg _)
    _ ≤ (2 * Y + 8 * (K * Y * (1 + log z)^2)) + 16 * Y := by
      rw [add_mul]; exact add_le_add hbig ((mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)).trans
        (sqrt_mul_one_add_log_sq_le hY))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hzn hy.le]

/-- For an arbitrary set of distinct natural products, it suffices to check size,
squarefreeness and the cutoff on its prime factors. -/
theorem subset_smoothSupport {Y z : ℝ} {D : Finset ℕ}
    (h : ∀ d ∈ D, (d : ℝ) ≤ Y ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) :
    D ⊆ smoothSupport Y z := by
  intro d hd
  obtain ⟨hsize, hsf, hsm⟩ := h d hd
  exact mem_smoothSupport.mpr ⟨hsize, hsf, fun p hp hpd ↦
    hsm p (hp.mem_primeFactors hpd hsf.ne_zero)⟩

/-- Smooth *superset* for a state, using the state's strict prime cutoff `p < s.w`.
The size cutoff `X` can move independently of the real level `s.E`.
There are no prefix tests or path multiplicities in this definition. -/
noncomputable def State.smoothCountSet (s : State) (X : ℝ) : Finset ℕ :=
  smoothSupport X ((s.w - 1 : ℕ) : ℝ)

@[simp] theorem mem_smoothCountSet {s : State} {X : ℝ} {d : ℕ} :
    d ∈ s.smoothCountSet X ↔ (d : ℝ) ≤ X ∧ Squarefree d ∧
      ∀ p : ℕ, p.Prime → p ∣ d → p < s.w := by
  rw [State.smoothCountSet, mem_smoothSupport]
  refine and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ ?_))
  constructor
  · intro h p hp hpd
    have hle := Nat.cast_le.mp (h p hp hpd)
    have := hp.pos
    omega
  · intro h p hp hpd
    exact Nat.cast_le.mpr (by have := h p hp hpd; omega)

theorem smoothCountSet_subset (s : State) (X : ℝ) : s.smoothCountSet X ⊆ smoothSupport X s.w := by
  intro d hd
  obtain ⟨hsize, hsf, hsm⟩ := mem_smoothCountSet.mp hd
  exact mem_smoothSupport.mpr ⟨hsize, hsf, fun p hp hpd ↦ Nat.cast_le.mpr (hsm p hp hpd).le⟩

/-- Convert the logarithmic factor at a moving cutoff to the original state's `b`.
The half-log assumption, not just `s.w ≤ X`, links `X` to the state's level. -/
theorem Good.smoothRatio_sq_le {s : State} (hs : s.Good) {X : ℝ} (hX : s.ell / 2 ≤ log X) :
    ((1 + log s.w) / (1 + log X))^2 ≤ 144 * b s.param := by
  have hw : (2 : ℝ) ≤ s.w := by exact_mod_cast hs.1
  have hw' := log_le_log (by norm_num : (0 : ℝ) < 2) hw
  have h2 : 1 / 2 ≤ log (2 : ℝ) := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
  have hlw := Good.log_w_pos hs
  have hlE := Good.ell_pos hs
  have hu := Good.one_le_param hs
  have hx' : 0 < 1 + log X := by linarith only [hX, hlE]
  have hu' : 0 < 1 + s.param := by linarith only [hu]
  have hm : (1 + log s.w) * (1 + s.param) ≤ 12 * (1 + log X) := calc
    _ ≤ (3 * log s.w) * (2 * s.param) := mul_le_mul
      (by linarith only [hw', h2]) (by linarith only [hu]) hu'.le (by positivity)
    _ = 6 * s.ell := by rw [State.param]; field_simp; ring
    _ ≤ _ := by linarith only [hX]
  have hr := (div_le_div_iff₀ hx' hu').mpr hm
  calc
    _ ≤ ((12 : ℝ) / (1 + s.param))^2 := pow_le_pow_left₀ (by positivity) hr 2
    _ = _ := by rw [b, div_pow]; ring

/-- The moving-base estimate. It holds for the inclusive cutoff at `s.w`, hence
also for the strict state support or any restricted subset. -/
theorem exists_smoothSupport_param_bound : ∃ C > (0 : ℝ), ∀ {s : State}, s.Good →
    ∀ {X : ℝ}, 1 ≤ X → s.ell / 2 ≤ log X →
      ((smoothSupport X s.w).card : ℝ) ≤ C * X * b s.param := by
  obtain ⟨C, hC, h⟩ := exists_smoothSupport_bound
  refine ⟨144 * C, by positivity, ?_⟩
  intro s hs X hX hlev
  have hw : (2 : ℝ) ≤ s.w := by exact_mod_cast hs.1
  calc
    _ ≤ C * X * ((1 + log s.w) / (1 + log X))^2 := h hX hw
    _ ≤ C * X * (144 * b s.param) := mul_le_mul_of_nonneg_left (Good.smoothRatio_sq_le hs hlev)
        (mul_nonneg hC.le (zero_le_one.trans hX))
    _ = _ := by ring

/-- Strict-cutoff form, ready for a path-independent upper bound by inclusion. -/
theorem exists_smoothCountSet_bound : ∃ C > (0 : ℝ), ∀ {s : State}, s.Good →
    ∀ {X : ℝ}, 1 ≤ X → s.ell / 2 ≤ log X →
      ((s.smoothCountSet X).card : ℝ) ≤ C * X * b s.param := by
  obtain ⟨C, hC, h⟩ := exists_smoothSupport_param_bound
  exact ⟨C, hC, fun {s} hs {X} hX hlev ↦
    (Nat.cast_le.mpr (card_le_card (smoothCountSet_subset s X))).trans (h hs hX hlev)⟩

/-- In particular the cutoff may be `s.E * exp (-t)`. The constant is chosen before
`t` and the state, and the case `t = 0` gives the full size cutoff `s.E`. -/
theorem exists_smoothCountSet_moving_bound : ∃ C > (0 : ℝ), ∀ {s : State}, s.Good →
    ∀ {t : ℝ}, t ≤ s.ell / 2 →
      ((s.smoothCountSet (s.E * exp (-t))).card : ℝ) ≤ C * (s.E * exp (-t)) * b s.param := by
  obtain ⟨C, hC, h⟩ := exists_smoothCountSet_bound
  refine ⟨C, hC, ?_⟩
  intro s hs t ht
  have hw : 0 < (s.w : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hs.1
  have hE := hw.trans_le hs.2
  have hlog : log (s.E * exp (-t)) = s.ell - t := by
    rw [log_mul hE.ne' (exp_pos _).ne', log_exp, State.ell]; ring
  have hlev : s.ell / 2 ≤ log (s.E * exp (-t)) := by linarith only [hlog, ht]
  exact h hs ((log_nonneg_iff (mul_pos hE (exp_pos _))).mp
    (by linarith only [Good.ell_pos hs, hlev])) hlev

/-- At full size `X = s.E` the half-log condition is automatic for a Good state. -/
theorem exists_smoothCountSet_full_bound : ∃ C > (0 : ℝ), ∀ {s : State}, s.Good →
    ((s.smoothCountSet s.E).card : ℝ) ≤ C * s.E * b s.param := by
  obtain ⟨C, hC, h⟩ := exists_smoothCountSet_moving_bound
  refine ⟨C, hC, fun hs ↦ ?_⟩
  simpa using h hs (t := 0) (by linarith only [Good.ell_pos hs])

end Pass31
