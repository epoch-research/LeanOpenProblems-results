import Submission.E138.Common

/-! # Prime periods and faithful modular site vectors

The periods and AP lengths are naturals. Starts, steps, multipliers, and digit
representatives may be signed. `site` is a function of the *site*, not of a
choice of AP presentation. -/

namespace E138.ModPath

/-- The canonical representative of `K*y` in a period. -/
def digit (q : ℕ) (K y : ℤ) : ℤ := (K*y) % (q : ℤ)

/-- The entire vector of canonical representatives at a site. -/
def site {m : ℕ} (q : Fin m → ℕ) (K y : ℤ) : Fin m → ℤ := fun j => digit (q j) K y

theorem digit_mem {q : ℕ} (hq : 0 < q) (K y : ℤ) :
    0 ≤ digit q K y ∧ digit q K y < (q : ℤ) :=
  ⟨Int.emod_nonneg _ (by exact_mod_cast hq.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hq)⟩

/-- Bertrand in successive disjoint dyadic intervals. -/
theorem exists_periods_dyadic (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ q : Fin m → ℕ, StrictMono q ∧ (∀ j, (q j).Prime) ∧
      ∀ j, 2^j.val * n < q j ∧ q j ≤ 2^(j.val+1) * n := by
  have h (j : Fin m) := Nat.exists_prime_lt_and_le_two_mul (2^j.val * n) (by positivity)
  choose q hp hlo hhi using h
  have hu (j : Fin m) : q j ≤ 2^(j.val+1) * n := by
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hhi j
  refine ⟨q, fun i j hij => ?_, hp, fun j => ⟨hlo j, hu j⟩⟩
  exact (hu i).trans_lt <| (Nat.mul_le_mul_right n
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val+1 ≤ j.val from hij))).trans_lt (hlo j)

/-- A convenient package of scale and arithmetic facts. The dyadic loss
`2^(m+1)` is a constant when the dimension is fixed. -/
structure Periods {m : ℕ} (q : Fin m → ℕ) (u : ℝ) (N : ℕ) : Prop where
  increasing : StrictMono q
  prime : ∀ j, (q j).Prime
  lower : ∀ j, u < (q j : ℝ)
  upper : ∀ j, (q j : ℝ) ≤ 2^(m+1) * u
  product_gt : N < ∏ j, q j

/-- No asymptotic argument is needed here: the ceil at the bottom of the
first dyadic interval allows `N = ⌈u^m⌉₊` and still gives a strict product bound. -/
theorem exists_periods {m N : ℕ} (hm : 0 < m) {u : ℝ} (hu : 1 ≤ u)
    (hN : N ≤ ⌈u⌉₊ ^ m) : ∃ q : Fin m → ℕ, Periods q u N := by
  let n := ⌈u⌉₊
  have hle : u ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < n := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨q, hq, hp, hd⟩ := exists_periods_dyadic m hn
  have hlo (j : Fin m) : n < q j := calc
    n ≤ 2^j.val * n := Nat.le_mul_of_pos_left _ (by positivity)
    _ < _ := (hd j).1
  refine ⟨q, hq, hp, fun j => hle.trans_lt (by exact_mod_cast hlo j), fun j => ?_, ?_⟩
  · have h' : q j ≤ 2^m * n := (hd j).2.trans (Nat.mul_le_mul_right n
      (Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt))
    have hc : (n : ℝ) ≤ 2*u := (Nat.ceil_lt_add_one (by linarith : 0 ≤ u)).le.trans (by linarith)
    calc
      (q j : ℝ) ≤ (2:ℝ)^m * (n : ℝ) := by exact_mod_cast h'
      _ ≤ (2:ℝ)^m * (2*u) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by rw [pow_succ]; ring
  · calc
      N ≤ n^m := hN
      _ < (n+1)^m := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hm.ne'
      _ = ∏ _j : Fin m, (n+1) := by simp
      _ ≤ _ := Finset.prod_le_prod' fun j _ => hlo j

/-- Exponential scale version with the exact ceil in the interval length. -/
theorem exists_exp_periods {m : ℕ} (hm : 0 < m) {A γ : ℝ}
    (hγ : 0 ≤ γ) (hA : A ≤ m*γ) (k : ℕ) :
    ∃ q : Fin m → ℕ, Periods q (Real.exp (γ*k)) ⌈Real.exp (A*k)⌉₊ := by
  apply exists_periods hm (Real.one_le_exp (by positivity))
  apply Nat.ceil_le.mpr
  calc Real.exp (A*k) ≤ Real.exp ((m:ℝ)*(γ*k)) := by
         apply Real.exp_le_exp.mpr
         simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg k)
       _ = Real.exp (γ*k)^m := Real.exp_nat_mul ..
       _ ≤ (⌈Real.exp (γ*k)⌉₊ : ℝ)^m := pow_le_pow_left₀ (Real.exp_pos _).le (Nat.le_ceil _) _
       _ = _ := by norm_cast

theorem Periods.coprime {m N : ℕ} {q : Fin m → ℕ} {u : ℝ} (p : Periods q u N) :
    Pairwise (fun i j => (q i).Coprime (q j)) :=
  fun i j hij => (Nat.coprime_primes (p.prime i) (p.prime j)).mpr (p.increasing.injective.ne hij)

/-- Equality of the digit vectors implies congruence of the unscaled sites
modulo the *whole product*. This part works with composite coprime periods too. -/
theorem modEq_prod_of_site_eq {m : ℕ} {q : Fin m → ℕ} {K x y : ℤ}
    (hp : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : ∀ j, IsCoprime (q j : ℤ) K) (heq : site q K x = site q K y) :
    x ≡ y [ZMOD ((∏ j, q j : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd, Nat.cast_prod]
  apply Fintype.prod_dvd_of_coprime (s := fun j => (q j : ℤ)) (fun i j hij => (hp hij).isCoprime)
  intro j
  have h : K*x ≡ K*y [ZMOD (q j : ℤ)] := congrFun heq j
  apply (hK j).dvd_of_dvd_mul_left
  simpa only [mul_sub] using h.dvd

/-- The site map is injective on the whole interval, not just on APs. -/
theorem site_injective_fin {m N : ℕ} {q : Fin m → ℕ} {K : ℤ}
    (hp : Pairwise (fun i j => (q i).Coprime (q j))) (hK : ∀ j, IsCoprime (q j : ℤ) K)
    (hN : N ≤ ∏ j, q j) : Function.Injective (fun y : Fin N => site q K y.val) := by
  intro x y hxy
  have h := modEq_prod_of_site_eq hp hK hxy
  change (x.val : ℤ) % _ = (y.val : ℤ) % _ at h
  have hx := x.isLt.trans_le hN
  have hy := y.isLt.trans_le hN
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy)] at h
  exact Fin.ext (by exact_mod_cast h)

/-- Every slot of every fitting positive-step AP reads a distinct site vector. -/
theorem site_injective_ap {m k N : ℕ} {q : Fin m → ℕ} {K : ℤ} {x d : ℕ}
    (hp : Pairwise (fun i j => (q i).Coprime (q j))) (hK : ∀ j, IsCoprime (q j : ℤ) K)
    (hN : N ≤ ∏ j, q j) (hd : 0 < d) (hfit : ∀ i : Fin k, x+i.val*d < N) :
    Function.Injective (fun i : Fin k => site q K (x + (i.val : ℤ)*d)) := by
  let f (i : Fin k) : Fin N := ⟨x+i.val*d, hfit i⟩
  intro i j he
  have h : f i = f j := site_injective_fin hp hK hN (by simpa [f] using he)
  have h' : x+i.val*d = x+j.val*d := congrArg Fin.val h
  exact Fin.ext <| Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h')

end E138.ModPath
