import FormalConjecturesUtil

/-! # Large prime allocations and simultaneous divisibility bounds. -/

open Filter Real Finset

namespace Erdos138.LF

/-- Explicit weak lower estimate for the number of primes up to `exp (2x)`.
We only compare to `3 exp x`, not to the main term. -/
theorem eventually_three_exp_le_primeCounting :
    ∀ᶠ x : ℝ in atTop, 3 * exp x ≤ (⌊exp (2*x)⌋₊.primeCounting : ℝ) := by
  have hg := (Real.tendsto_exp_div_pow_atTop 1).eventually (eventually_ge_atTop 32)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hg] with x hx h
  simp only [pow_one] at h
  have hex : 32 * x ≤ exp x := (le_div_iff₀ (by linarith)).mp h
  have he := Real.exp_pos x
  have hxx : 1 < exp (2*x) := Real.one_lt_exp_iff.mpr (by linarith)
  have hlog : log (exp (2*x) + 2) ≤ log 3 + 2*x := by
    calc
      _ ≤ log (3 * exp (2*x)) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hb := Chebyshev.pi_ge' hxx
  apply le_trans _ hb
  apply (le_div_iff₀ (Real.log_pos hxx)).mpr
  rw [Real.log_exp]
  have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hxx.le)
  have hs : exp (2*x) = exp x * exp x := by rw [two_mul, Real.exp_add]
  rw [hs] at h4 hlog ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hex) he.le,
    mul_nonneg (show 0 ≤ 10*x - 5 by linarith) (show 0 ≤ exp x - 1 by linarith)]

/-- There are at least `floor (exp x)` distinct primes strictly above `exp x`
and at most `exp (2x)`, for every large positive `x`. -/
theorem eventually_prime_pool : ∀ᶠ x : ℝ in atTop,
    ∃ S : Finset ℕ, ⌊exp x⌋₊ ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ exp x < p ∧ (p : ℝ) ≤ exp (2*x) := by
  filter_upwards [eventually_three_exp_le_primeCounting, eventually_ge_atTop (1:ℝ)] with x hx hx'
  let lo := ⌊exp x⌋₊
  let hi := ⌊exp (2*x)⌋₊
  let S := hi.primesLE \ lo.primesLE
  refine ⟨S, ?_, ?_⟩
  · have hu : lo.primesLE.card ≤ lo+1 := by
      rw [Nat.primesLE_eq_filter_range]
      simpa using (Finset.card_filter_le (Finset.range (lo+1)) Nat.Prime)
    have hl : lo+lo+1 ≤ hi.primesLE.card := by
      rw [Nat.primesLE_card_eq_primeCounting]
      have h' : (lo:ℝ) ≤ exp x := Nat.floor_le (exp_pos x).le
      have e' : 1 ≤ exp x := Real.one_le_exp (by linarith)
      exact_mod_cast (show (lo:ℝ)+lo+1 ≤ (hi.primeCounting:ℝ) by dsimp [hi] at *; linarith)
    have h₀ := Finset.le_card_sdiff lo.primesLE hi.primesLE
    dsimp only [S]; omega
  · intro p hp
    obtain ⟨hhi,hlo⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hhi
    have hlt : lo < p := by by_contra! hc; exact hlo (Nat.mem_primesLE.mpr ⟨hc,hpr⟩)
    exact ⟨hpr, Nat.lt_of_floor_lt hlt, (Nat.cast_le.mpr hle).trans (Nat.floor_le (exp_pos _).le)⟩

/-- Any fixed polynomial times a fixed constant is eventually at most an exponential of any
fixed positive rate. Both the variable and the polynomial are natural numbers. -/
theorem eventually_nat_poly_le_exp (A D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, (A * k^D : ℕ) ≤ exp (η*k) := by
  have hh := (tendsto_exp_mul_div_rpow_atTop (D:ℝ) η hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop (A:ℝ)), eventually_gt_atTop (0:ℕ)] with k h hk
  simp only [Function.comp_apply, Real.rpow_natCast] at h
  push_cast
  exact (le_div_iff₀ (by positivity)).mp h

/-- Allocate distinct prime moduli larger than the progression length, indexed by any finite
set of polynomially bounded size. -/
theorem eventually_prime_allocation (A D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ (ι : Type*) [Fintype ι], Fintype.card ι ≤ A*k^D →
      ∃ r : ι ↪ ℕ, ∀ z : ι, (r z).Prime ∧ k < r z ∧ exp (η*k) < r z ∧
        (r z : ℝ) ≤ exp (2*η*k) := by
  have h := (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually eventually_prime_pool
  filter_upwards [h, eventually_nat_poly_le_exp A D hη, eventually_nat_poly_le_exp 1 1 hη]
    with k hk hpol hkex
  obtain ⟨S,hcard,hgood⟩ := hk
  intro ι _ hm
  have he : Fintype.card ι ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    exact hm.trans ((Nat.le_floor hpol).trans hcard)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le he
  refine ⟨u.trans (Function.Embedding.subtype _), fun z => ?_⟩
  obtain ⟨hp,hlo,hhi⟩ := hgood (u z) (u z).property
  have hx : (k : ℝ) ≤ exp (η*k) := by simpa using hkex
  exact ⟨hp, Nat.cast_lt.mp (hx.trans_lt hlo), hlo, by simpa [mul_assoc] using hhi⟩

/-- Uniform divisor budget: distinct primes `r(z)` with `exp L ≤ r(z)` dividing the same
positive `γ` consume at least `L` of its logarithm per label. -/
theorem card_mul_le_log_of_primes_dvd {ι : Type*} (S : Finset ι) (r : ι → ℕ)
    (hinj : Set.InjOn r (S : Set ι)) (γ : ℕ) (hγ : 0 < γ) {L : ℝ}
    (h : ∀ z ∈ S, (r z).Prime ∧ exp L ≤ r z ∧ r z ∣ γ) :
    (S.card : ℝ) * L ≤ log γ := by
  classical
  have hsub : S.image r ⊆ γ.primeFactors := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(h z hz).1, (h z hz).2.2,hγ.ne'⟩
  have hd := (Finset.prod_dvd_prod_of_subset (S.image r) γ.primeFactors id hsub).trans
    (Nat.prod_primeFactors_dvd γ)
  rw [Finset.prod_image hinj] at hd
  have hu : (∏ z ∈ S, (r z : ℝ)) ≤ (γ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hγ hd
  have hl : exp L ^ S.card ≤ ∏ z ∈ S, (r z : ℝ) := by
    simpa using Finset.prod_le_prod (s := S) (fun _ _ ↦ (exp_pos L).le) (fun z hz ↦ (h z hz).2.1)
  have hh := Real.log_le_log (pow_pos (exp_pos L) S.card) (hl.trans hu)
  simpa using hh

end Erdos138.LF

namespace Erdos138.LF

/-- Allocation at the variable-height stages. The number of available primary keys can grow
superpolynomially in the progression length, but it is at most the displayed exact bound. -/
theorem eventually_stage_primes :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type*) [Fintype ι],
      Fintype.card ι ≤ (4*(n^16)^2+1)^(n^3) →
        ∃ r : ι ↪ ℕ, ∀ z : ι, (r z).Prime ∧ n^16 < r z ∧
          exp ((n:ℝ)^11) < r z ∧ (r z : ℝ) ≤ exp (2*(n:ℝ)^11) := by
  have h := ((tendsto_pow_atTop (α := ℝ) (n := 11) (by decide)).comp
    tendsto_natCast_atTop_atTop).eventually eventually_prime_pool
  filter_upwards [h, eventually_nat_poly_le_exp 5 32 (η := 1) one_pos,
      eventually_nat_poly_le_exp 1 16 (η := 1) one_pos, eventually_ge_atTop (1:ℕ)]
    with n hpool hmod hpol hn
  obtain ⟨S,hcard,hgood⟩ := hpool
  simp only [one_mul] at hmod hpol
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : (4*(n^16)^2+1 : ℕ) ≤ 5*n^32 := by
    have h1 := Nat.one_le_pow 32 n hn
    rw [←pow_mul]; norm_num; omega
  have hs' : ((4*(n^16)^2+1 : ℕ):ℝ) ≤ exp n := (Nat.cast_le.mpr hs).trans hmod
  have hcap : (((4*(n^16)^2+1)^(n^3):ℕ):ℝ) ≤ exp ((n:ℝ)^11) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ exp n ^ (n^3) := by gcongr
      _ = exp ((n:ℝ)^4) := by rw [←exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := exp_le_exp.mpr (pow_le_pow_right₀ hnR (by decide))
  intro ι _ hm
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := ↥S) (by
    rw [Fintype.card_coe]; exact hm.trans ((Nat.le_floor hcap).trans hcard))
  refine ⟨u.trans (Function.Embedding.subtype _), fun z => ?_⟩
  obtain ⟨hp,hlo,hhi⟩ := hgood (u z) (u z).property
  have hl : ((n^16:ℕ):ℝ) ≤ exp ((n:ℝ)^11) :=
    hpol.trans (exp_le_exp.mpr (le_self_pow₀ hnR (by decide)))
  exact ⟨hp, Nat.cast_lt.mp (hl.trans_lt hlo), hlo, hhi⟩

/-- Exact stage bad-label count, independent of the number of available keys. For compatibility
with a larger threshold on degenerate labels this is stated with one unit of constant slack. -/
theorem card_le_stageJ_of_primes_dvd {ι : Type*} (S : Finset ι) (r : ι ↪ ℕ)
    (n A γ : ℕ) (hn : 0 < n) (hγ : 0 < γ)
    (pr : ∀ z : ι, (r z).Prime) (hr : ∀ z : ι, exp ((n:ℝ)^11) < (r z : ℝ))
    (hdiv : ∀ z ∈ S, r z ∣ γ)
    (hsize : (γ : ℝ) ≤ exp ((4*(A:ℝ)+6)*(n:ℝ)^13)) :
    S.card ≤ (4*A+7)*n^2 := by
  have h := card_mul_le_log_of_primes_dvd S r r.injective.injOn γ hγ
    (fun z hz ↦ ⟨pr z, (hr z).le, hdiv z hz⟩)
  have hlog := Real.log_le_log (show (0:ℝ) < γ by exact_mod_cast hγ) hsize
  rw [Real.log_exp] at hlog
  have hc : (S.card:ℝ) ≤ (4*(A:ℝ)+6)*(n:ℝ)^2 := by
    apply le_of_mul_le_mul_right (a := (n:ℝ)^11) _ (by positivity)
    calc
      _ ≤ log γ := h
      _ ≤ _ := hlog
      _ = _ := by ring
  apply (show S.card ≤ (4*A+6)*n^2 from by exact_mod_cast hc).trans
  exact Nat.mul_le_mul_right _ (by omega)

end Erdos138.LF
