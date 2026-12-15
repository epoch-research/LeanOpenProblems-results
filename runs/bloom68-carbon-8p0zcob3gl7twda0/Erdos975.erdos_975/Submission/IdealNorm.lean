import FormalConjecturesUtil

/-!
# Erdős Problem 975 — Number Field Ideal Norm Arithmetic Function & Dirichlet Inverse Bounds

For any number field `K`, this module packages the ideal-norm counting function
`d ↦ #{I : Ideal (𝓞 K) | Ideal.absNorm I = d}` as a multiplicative `ArithmeticFunction ℤ`
(`idealNormArith K`), establishes its Cesàro mean asymptotic `(∑_{d ≤ N} a_K(d)) / N → κ_K > 0`
from `NumberField.Ideal.tendsto_norm_le_div_atTop₀`, proves its prime-level splitting formula
via `primesOverFinset`, proves multiplicativity of general Dirichlet inverses, and establishes
the uniform `ℓ¹` prime-power bound `∑_{k < M} |(a_K⁻¹)(p^k)| ≤ 2^[K : ℚ]` for all primes `p`.
-/

open Filter Real Polynomial NumberField UniqueFactorizationMonoid Finset.HasAntidiagonal
open scoped Finset Topology NumberField nonZeroDivisors

namespace Erdos975

/- Section 1: Multiplicativity of Dirichlet inverses and prime-power antidiagonal expansion -/

/-- If `f : ArithmeticFunction ℤ` is multiplicative (`f 1 = 1`), then its Dirichlet inverse
`ArithmeticFunction.dirichletInverse f invertibleOne` is also multiplicative. -/
theorem isMultiplicative_dirichletInverse {f : ArithmeticFunction ℤ}
    (hf : f.IsMultiplicative) :
    let h1 : Invertible (f 1) := hf.1.symm ▸ invertibleOne
    (ArithmeticFunction.dirichletInverse f h1).IsMultiplicative := by
  intro h1
  set g : ArithmeticFunction ℤ := ArithmeticFunction.dirichletInverse f h1
  have hfg : f * g = 1 := ArithmeticFunction.self_mul_dirichletInverse f h1
  have hg1 : g 1 = 1 := by
    have h_inv : ⅟(f 1) = (1 : ℤ) := by
      apply mul_left_cancel₀ (a := f 1) (by rw [hf.1]; exact one_ne_zero)
      rw [mul_invOf_self, hf.1, mul_one]
    simpa [g, ArithmeticFunction.dirichletInverse] using h_inv
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨hg1, ?_⟩
  -- Strong induction on `S = m * n`
  suffices hmain : ∀ S : ℕ, ∀ m n : ℕ, m * n = S → m ≠ 0 → n ≠ 0 → m.Coprime n →
      g (m * n) = g m * g n by
    intro m n hm hn hcop
    exact hmain (m * n) m n rfl hm hn hcop
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro m n hS hm hn hcop
    by_cases hm1 : m = 1
    · subst hm1; simp [hg1]
    by_cases hn1 : n = 1
    · subst hn1; simp [hg1]
    have hmn_gt1 : 1 < m * n := by
      have : 2 ≤ m := by omega
      have : 2 ≤ n := by omega
      nlinarith
    have hfg_mn : (f * g) (m * n) = 0 := by
      rw [hfg]
      simp [Nat.ne_of_gt hmn_gt1]
    have hfg_m : (f * g) m = 0 := by
      rw [hfg]
      simp [hm1]
    have hfg_n : (f * g) n = 0 := by
      rw [hfg]
      simp [hn1]
    -- Expand `(f * g) (m * n)` and `(f * g) m * (f * g) n` over `m.divisors ×ˢ n.divisors`
    have hexpand_single : ∀ k : ℕ, k ≠ 0 →
        (f * g) k = ∑ d ∈ k.divisors, f (k / d) * g d := by
      intro k hk
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' fun x y ↦ f x * g y]
    have hlhs :
        (f * g) (m * n) =
          ∑ p ∈ m.divisors ×ˢ n.divisors,
            f ((m / p.1) * (n / p.2)) * g (p.1 * p.2) := by
      rw [hexpand_single (m * n) (mul_ne_zero hm hn), hcop.divisors_mul]
      refine Finset.sum_nbij' (fun d ↦ (d.gcd m, d.gcd n)) (fun p ↦ p.1 * p.2) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d m, hm⟩, ⟨Nat.gcd_dvd_right d n, hn⟩⟩
      · intro p hp
        rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        rw [ ← hcop.divisors_mul ]
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hm hn⟩
      · intro d hd
        rw [← hcop.divisors_mul, Nat.mem_divisors] at hd
        exact (hcop.gcd_mul d).symm.trans (Nat.gcd_eq_left hd.1)
      · intro p hp
        rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        have hc1 : p.1.Coprime n := hcop.coprime_dvd_left hp.1.1
        have hc2 : p.2.Coprime m := hcop.symm.coprime_dvd_left hp.2.1
        ext
        · dsimp
          rw [mul_comm p.1 p.2, hc2.gcd_mul_left_cancel, Nat.gcd_eq_left hp.1.1]
        · dsimp
          rw [hc1.gcd_mul_left_cancel, Nat.gcd_eq_left hp.2.1]
      · intro d hd
        rw [← hcop.divisors_mul, Nat.mem_divisors] at hd
        have hd_eq : d.gcd m * d.gcd n = d :=
          (hcop.gcd_mul d).symm.trans (Nat.gcd_eq_left hd.1)
        dsimp
        rw [hd_eq, Nat.div_mul_div_comm (Nat.gcd_dvd_right d m) (Nat.gcd_dvd_right d n), hd_eq]
    have hrhs :
        (f * g) m * (f * g) n =
          ∑ p ∈ m.divisors ×ˢ n.divisors,
            f ((m / p.1) * (n / p.2)) * (g p.1 * g p.2) := by
      rw [hexpand_single m hm, hexpand_single n hn, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
      have hcop_div : (m / p.1).Coprime (n / p.2) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hp.1.1)).coprime_dvd_right
          (Nat.div_dvd_of_dvd hp.2.1)
      rw [hf.2 hcop_div]
      ring
    -- Subtract `hrhs` from `hlhs`; every proper pair `(d₁, d₂) ≠ (m, n)` cancels by `ih`!
    have hdiff :
        ∑ p ∈ m.divisors ×ˢ n.divisors,
            f ((m / p.1) * (n / p.2)) * (g (p.1 * p.2) - g p.1 * g p.2) = 0 := by
      have h0 : (f * g) (m * n) - (f * g) m * (f * g) n = 0 := by rw [hfg_mn, hfg_m, hfg_n]; ring
      rw [hlhs, hrhs, ← Finset.sum_sub_distrib] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hmem_top : (m, n) ∈ m.divisors ×ˢ n.divisors :=
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl m, hm⟩,
        Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem_top] at hdiff
    have herase_zero :
        ∑ p ∈ (m.divisors ×ˢ n.divisors).erase (m, n),
            f ((m / p.1) * (n / p.2)) * (g (p.1 * p.2) - g p.1 * g p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_mem⟩
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp_mem
      have hd1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp_mem.1.1 (Nat.pos_of_ne_zero hm)
      have hd2_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hp_mem.2.1 (Nat.pos_of_ne_zero hn)
      have hd1_le : p.1 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hp_mem.1.1
      have hd2_le : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_mem.2.1
      have hlt : p.1 * p.2 < S := by
        rw [← hS]
        rcases lt_or_eq_of_le hd1_le with h1 | h1
        · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hd2_pos)
            (Nat.mul_le_mul_left m hd2_le)
        · have h2 : p.2 < n := lt_of_le_of_ne hd2_le fun h2 ↦ hp_ne (Prod.ext h1 h2)
          rw [h1]
          exact Nat.mul_lt_mul_of_pos_left h2 (Nat.pos_of_ne_zero hm)
      have hcop_p : p.1.Coprime p.2 :=
        (hcop.coprime_dvd_left hp_mem.1.1).coprime_dvd_right hp_mem.2.1
      rw [ih (p.1 * p.2) hlt p.1 p.2 rfl hd1_pos.ne' hd2_pos.ne' hcop_p, sub_self, mul_zero]
    rw [herase_zero, add_zero, Nat.div_self (Nat.pos_of_ne_zero hm),
      Nat.div_self (Nat.pos_of_ne_zero hn), mul_one, hf.1, one_mul, sub_eq_zero] at hdiff
    exact hdiff

/-- Prime-power evaluation of Dirichlet convolution:
`(F * G) (p ^ k) = ∑ x ∈ antidiagonal k, F (p ^ x.1) * G (p ^ x.2)`. -/
theorem mul_apply_prime_pow {R : Type*} [Semiring R] (F G : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F * G) (p ^ k) = ∑ x ∈ antidiagonal k, F (p ^ x.1) * G (p ^ x.2) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun a b ↦ F a * G b,
    Nat.divisors_prime_pow hp, Finset.sum_map, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.pow_div hik hp.pos]
  rfl

/- Section 2: Number field ideal-norm arithmetic function & Cesàro asymptotic -/

/-- Arithmetic function counting ideals of `𝓞 K` of given absolute norm `d ≥ 1`. -/
noncomputable def idealNormArith (K : Type*) [Field K] [NumberField K] :
    ArithmeticFunction ℤ where
  toFun d := if d = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d} : ℤ)
  map_zero' := rfl

theorem idealNormArith_apply_of_pos (K : Type*) [Field K] [NumberField K] {d : ℕ} (hd : 1 ≤ d) :
    idealNormArith K d = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d} : ℤ) := by
  simp [idealNormArith, Nat.ne_of_gt hd]

theorem idealNormArith_nonneg (K : Type*) [Field K] [NumberField K] (d : ℕ) :
    0 ≤ idealNormArith K d := by
  by_cases hd : d = 0
  · simp [idealNormArith, hd]
  · simp [idealNormArith, hd]

@[simp]
theorem idealNormArith_apply_one (K : Type*) [Field K] [NumberField K] :
    idealNormArith K 1 = 1 := by
  rw [idealNormArith_apply_of_pos K (le_refl 1)]
  have _ : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
    { default := ⟨⊤, Ideal.absNorm_eq_one_iff.mpr rfl⟩
      uniq := fun ⟨I, hI⟩ ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
  simp

/-- Coprime multiplicativity of `idealNormArith K`, proved via `(I ⊔ span {d₁}, I ⊔ span {d₂})`. -/
theorem isMultiplicative_idealNormArith (K : Type*) [Field K] [NumberField K] :
    (idealNormArith K).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨idealNormArith_apply_one K, ?_⟩
  intro d₁ d₂ hd₁ hd₂ hcop
  rw [idealNormArith_apply_of_pos K (Nat.pos_of_ne_zero (mul_ne_zero hd₁ hd₂)),
    idealNormArith_apply_of_pos K (Nat.pos_of_ne_zero hd₁),
    idealNormArith_apply_of_pos K (Nat.pos_of_ne_zero hd₂), ← Nat.cast_mul]
  congr 1
  rw [← Nat.card_prod]
  -- Bézout coefficients `u * d₁ + v * d₂ = 1` in `ℤ`
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  have huv_K : (u : 𝓞 K) * (d₁ : 𝓞 K) + (v : 𝓞 K) * (d₂ : 𝓞 K) = 1 := by
    exact_mod_cast huv
  let fwd : {I : Ideal (𝓞 K) // Ideal.absNorm I = d₁ * d₂} →
      {J₁ : Ideal (𝓞 K) // Ideal.absNorm J₁ = d₁} ×
        {J₂ : Ideal (𝓞 K) // Ideal.absNorm J₂ = d₂} := fun ⟨I, hI⟩ ↦
    let J₁ : Ideal (𝓞 K) := I ⊔ Ideal.span {(d₁ : 𝓞 K)}
    let J₂ : Ideal (𝓞 K) := I ⊔ Ideal.span {(d₂ : 𝓞 K)}
    have hprod : J₁ * J₂ = I := by
      apply le_antisymm
      · rw [Ideal.mul_le]
        intro a ha b hb
        rw [Submodule.mem_sup] at ha hb
        rcases ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
        rcases hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        rw [Ideal.mem_span_singleton] at ha₂ hb₂
        rcases ha₂ with ⟨q₁, rfl⟩
        rcases hb₂ with ⟨q₂, rfl⟩
        have hmem12 : ((d₁ : 𝓞 K) * q₁) * ((d₂ : 𝓞 K) * q₂) ∈ I := by
          have hnorm_mem : ((d₁ * d₂ : ℕ) : 𝓞 K) ∈ I := by
            rw [← hI]
            exact Ideal.absNorm_mem I
          have hrew : ((d₁ : 𝓞 K) * q₁) * ((d₂ : 𝓞 K) * q₂) =
              (q₁ * q₂) * ((d₁ * d₂ : ℕ) : 𝓞 K) := by push_cast; ring
          rw [hrew]
          exact I.mul_mem_left _ hnorm_mem
        have hdecomp : (a₁ + (d₁ : 𝓞 K) * q₁) * (b₁ + (d₂ : 𝓞 K) * q₂) =
            a₁ * (b₁ + (d₂ : 𝓞 K) * q₂) + ((d₁ : 𝓞 K) * q₁) * b₁ +
              ((d₁ : 𝓞 K) * q₁) * ((d₂ : 𝓞 K) * q₂) := by ring
        rw [hdecomp]
        exact I.add_mem (I.add_mem (I.mul_mem_right _ ha₁) (I.mul_mem_left _ hb₁)) hmem12
      · intro x hx
        have hx_eq : x = x * ((v : 𝓞 K) * (d₂ : 𝓞 K)) + ((u : 𝓞 K) * (d₁ : 𝓞 K)) * x := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * ((u : 𝓞 K) * (d₁ : 𝓞 K) + (v : 𝓞 K) * (d₂ : 𝓞 K)) := by rw [huv_K]
            _ = _ := by ring
        rw [hx_eq]
        refine Submodule.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul (Submodule.mem_sup_left hx)
            (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨v, mul_comm _ _⟩))
        · exact Ideal.mul_mem_mul
            (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨u, mul_comm _ _⟩))
            (Submodule.mem_sup_left hx)
    have hJ1_dvd : Ideal.absNorm J₁ ∣ d₁ ^ Module.finrank ℤ (𝓞 K) := by
      have hle : Ideal.span {(d₁ : 𝓞 K)} ≤ J₁ := le_sup_right
      have hdvd_ideal : J₁ ∣ Ideal.span {(d₁ : 𝓞 K)} := Ideal.dvd_iff_le.mpr hle
      obtain ⟨C, hC⟩ := hdvd_ideal
      have hnorm_span : Ideal.absNorm (Ideal.span {(d₁ : 𝓞 K)}) = d₁ ^ Module.finrank ℤ (𝓞 K) := by
        rw [Ideal.absNorm_span_singleton]
        have hnorm_alg : Algebra.norm ℤ (d₁ : 𝓞 K) = (d₁ : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
          simpa using Algebra.norm_algebraMap (S := 𝓞 K) (d₁ : ℤ)
        rw [hnorm_alg, Int.natAbs_pow, Int.natAbs_natCast]
      exact ⟨Ideal.absNorm C, by rw [← map_mul, ← hC, hnorm_span]⟩
    have hJ2_dvd : Ideal.absNorm J₂ ∣ d₂ ^ Module.finrank ℤ (𝓞 K) := by
      have hle : Ideal.span {(d₂ : 𝓞 K)} ≤ J₂ := le_sup_right
      obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
      have hnorm_span : Ideal.absNorm (Ideal.span {(d₂ : 𝓞 K)}) = d₂ ^ Module.finrank ℤ (𝓞 K) := by
        rw [Ideal.absNorm_span_singleton]
        have hnorm_alg : Algebra.norm ℤ (d₂ : 𝓞 K) = (d₂ : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
          simpa using Algebra.norm_algebraMap (S := 𝓞 K) (d₂ : ℤ)
        rw [hnorm_alg, Int.natAbs_pow, Int.natAbs_natCast]
      exact ⟨Ideal.absNorm C, by rw [← map_mul, ← hC, hnorm_span]⟩
    have hmul_norm : Ideal.absNorm J₁ * Ideal.absNorm J₂ = d₁ * d₂ := by
      rw [← map_mul, hprod, hI]
    have hJ1_eq : Ideal.absNorm J₁ = d₁ := by
      have hcop1 : (Ideal.absNorm J₁).Coprime d₂ :=
        (hcop.pow_left _).coprime_dvd_left hJ1_dvd
      have hdvd1 : Ideal.absNorm J₁ ∣ d₁ :=
        hcop1.dvd_of_dvd_mul_right ⟨Ideal.absNorm J₂, hmul_norm.symm⟩
      have hcop2 : (Ideal.absNorm J₂).Coprime d₁ :=
        (hcop.symm.pow_left _).coprime_dvd_left hJ2_dvd
      have hdvd2 : Ideal.absNorm J₂ ∣ d₂ :=
        hcop2.dvd_of_dvd_mul_left ⟨Ideal.absNorm J₁, by linarith⟩
      have hle1 : Ideal.absNorm J₁ ≤ d₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero hd₁) hdvd1
      have hle2 : Ideal.absNorm J₂ ≤ d₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero hd₂) hdvd2
      nlinarith [Nat.pos_of_ne_zero hd₁, Nat.pos_of_ne_zero hd₂]
    have hJ2_eq : Ideal.absNorm J₂ = d₂ := by
      nlinarith [Nat.pos_of_ne_zero hd₁, hJ1_eq, hmul_norm]
    (⟨J₁, hJ1_eq⟩, ⟨J₂, hJ2_eq⟩)
  let bwd : {J₁ : Ideal (𝓞 K) // Ideal.absNorm J₁ = d₁} ×
      {J₂ : Ideal (𝓞 K) // Ideal.absNorm J₂ = d₂} →
      {I : Ideal (𝓞 K) // Ideal.absNorm I = d₁ * d₂} := fun ⟨⟨J₁, hJ₁⟩, ⟨J₂, hJ₂⟩⟩ ↦
    ⟨J₁ * J₂, by rw [map_mul, hJ₁, hJ₂]⟩
  refine Nat.card_congr
    { toFun := fwd
      invFun := bwd
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨I, hI⟩
    ext1
    dsimp [fwd, bwd]
    -- Re-use the `J₁ * J₂ = I` proof encapsulated in `(fwd ⟨I, hI⟩)`
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro a ha b hb
      rw [Submodule.mem_sup] at ha hb
      rcases ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      rw [Ideal.mem_span_singleton] at ha₂ hb₂
      rcases ha₂ with ⟨q₁, rfl⟩
      rcases hb₂ with ⟨q₂, rfl⟩
      have hmem12 : ((d₁ : 𝓞 K) * q₁) * ((d₂ : 𝓞 K) * q₂) ∈ I := by
        have hnorm_mem : ((d₁ * d₂ : ℕ) : 𝓞 K) ∈ I := hI ▸ Ideal.absNorm_mem I
        have hrew : ((d₁ : 𝓞 K) * q₁) * ((d₂ : 𝓞 K) * q₂) =
            (q₁ * q₂) * ((d₁ * d₂ : ℕ) : 𝓞 K) := by push_cast; ring
        rw [hrew]
        exact I.mul_mem_left _ hnorm_mem
      have hdecomp : (a₁ + (d₁ : 𝓞 K) * q₁) * (b₁ + (d₂ : 𝓞 K) * q₂) =
          a₁ * (b₁ + (d₂ : 𝓞 K) * q₂) + ((d₁ : 𝓞 K) * q₁) * b₁ +
            ((d₁ : 𝓞 K) * q₁) * ((d₂ : 𝓞 K) * q₂) := by ring
      rw [hdecomp]
      exact I.add_mem (I.add_mem (I.mul_mem_right _ ha₁) (I.mul_mem_left _ hb₁)) hmem12
    · intro x hx
      have hx_eq : x = x * ((v : 𝓞 K) * (d₂ : 𝓞 K)) + ((u : 𝓞 K) * (d₁ : 𝓞 K)) * x := by
        calc x = x * 1 := (mul_one x).symm
          _ = x * ((u : 𝓞 K) * (d₁ : 𝓞 K) + (v : 𝓞 K) * (d₂ : 𝓞 K)) := by rw [huv_K]
          _ = _ := by ring
      rw [hx_eq]
      exact Submodule.add_mem _
        (Ideal.mul_mem_mul (Submodule.mem_sup_left hx)
          (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨v, mul_comm _ _⟩)))
        (Ideal.mul_mem_mul
          (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨u, mul_comm _ _⟩))
          (Submodule.mem_sup_left hx))
  · rintro ⟨⟨J₁, hJ₁⟩, ⟨J₂, hJ₂⟩⟩
    ext1 <;> ext1 <;> dsimp [fwd, bwd]
    · apply le_antisymm
      · rw [sup_le_iff, Ideal.span_singleton_le_iff_mem]
        exact ⟨Ideal.mul_le_left, hJ₁ ▸ Ideal.absNorm_mem J₁⟩
      · intro x hx
        have hd₂_mem : (d₂ : 𝓞 K) ∈ J₂ := hJ₂ ▸ Ideal.absNorm_mem J₂
        have hx_eq : x = x * ((v : 𝓞 K) * (d₂ : 𝓞 K)) + (d₁ : 𝓞 K) * ((u : 𝓞 K) * x) := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * ((u : 𝓞 K) * (d₁ : 𝓞 K) + (v : 𝓞 K) * (d₂ : 𝓞 K)) := by rw [huv_K]
            _ = _ := by ring
        rw [hx_eq]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Ideal.mul_mem_mul hx (J₂.mul_mem_left _ hd₂_mem)))
          (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨(u : 𝓞 K) * x, rfl⟩))
    · apply le_antisymm
      · rw [sup_le_iff, Ideal.span_singleton_le_iff_mem]
        exact ⟨Ideal.mul_le_right, hJ₂ ▸ Ideal.absNorm_mem J₂⟩
      · intro x hx
        have hd₁_mem : (d₁ : 𝓞 K) ∈ J₁ := hJ₁ ▸ Ideal.absNorm_mem J₁
        have hx_eq : x = ((u : 𝓞 K) * (d₁ : 𝓞 K)) * x + (d₂ : 𝓞 K) * ((v : 𝓞 K) * x) := by
          calc x = 1 * x := (one_mul x).symm
            _ = ((u : 𝓞 K) * (d₁ : 𝓞 K) + (v : 𝓞 K) * (d₂ : 𝓞 K)) * x := by rw [huv_K]
            _ = _ := by ring
        rw [hx_eq]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Ideal.mul_mem_mul (J₁.mul_mem_left _ hd₁_mem) hx))
          (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨(v : 𝓞 K) * x, rfl⟩))

/-- Cesàro mean asymptotic `(∑_{d=1}^N idealNormArith K d) / N → κ_K > 0` for any number field `K`. -/
theorem tendsto_sum_idealNormArith_div (K : Type*) [Field K] [NumberField K] :
    ∃ κ > (0 : ℝ),
      Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (idealNormArith K d : ℝ)) / (N : ℝ))
        atTop (𝓝 κ) := by
  let κ : ℝ :=
    (2 ^ InfinitePlace.nrRealPlaces K * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K *
        Units.regulator K * (classNumber K : ℝ)) /
      ((Units.torsionOrder K : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|)
  have hκ_pos : 0 < κ := by
    have hreg : 0 < Units.regulator K := Units.regulator_pos K
    have hcl : 0 < (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
    have htor : 0 < (Units.torsionOrder K : ℝ) := by exact_mod_cast Units.torsionOrder_pos K
    have hdisc : 0 < Real.sqrt |(NumberField.discr K : ℝ)| := by
      refine Real.sqrt_pos.mpr (abs_pos.mpr ?_)
      exact_mod_cast NumberField.discr_ne_zero K
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [κ]
    positivity
  refine ⟨κ, hκ_pos, ?_⟩
  have hbase := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp [Function.comp]
  congr 1
  -- Partition `{I : (Ideal (𝓞 K))⁰ // absNorm I ≤ N}` by `absNorm I ∈ Finset.Icc 1 N`
  classical
  have hfin : Finite {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} := by
    have heq : {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} =
        {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} := by
      ext I; simp
    have hfin_set : {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)}.Finite := by
      rw [heq]
      exact Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) N
    exact hfin_set.to_subtype
  let _ : Fintype {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} :=
    Fintype.ofFinite _
  have hcard_eq :
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} =
        ∑ d ∈ Finset.Icc 1 N,
          #(Finset.univ.filter fun
            I : {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} ↦
              Ideal.absNorm (I.1 : Ideal (𝓞 K)) = d) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_eq_sum_card_fiberwise fun I _ ↦ Finset.mem_Icc.mpr
      ⟨Ideal.absNorm_pos_of_nonZeroDivisors I.1, by exact_mod_cast I.2⟩
  rw [hcard_eq]
  push_cast
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
  rw [idealNormArith_apply_of_pos K hd1]
  norm_cast
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨⟨I, _⟩, hmem⟩ ↦ ⟨I.1, (Finset.mem_filter.mp hmem).2⟩
      invFun := fun ⟨I, hI⟩ ↦
        have hI_ne : I ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by omega)
        ⟨⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI_ne⟩, by exact_mod_cast (hI ▸ hdN)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩
      left_inv := fun ⟨⟨⟨I, hI0⟩, hle⟩, hmem⟩ ↦ rfl
      right_inv := fun ⟨I, hI⟩ ↦ rfl }

/- Section 3: Prime-level formula & uniform prime-power `ℓ¹` bound on `(idealNormArith K)⁻¹` -/

/-- Adapted from Tau Ceti (`PrimeIdeal.lean`): at most `[K : ℚ]` prime ideals of `𝓞 K` lie over
any nonzero maximal ideal of `ℤ`. -/
theorem card_primesOverFinset_le_finrank (K : Type*) [Field K] [NumberField K]
    {p : Ideal ℤ} [p.IsMaximal] (hp0 : p ≠ ⊥) :
    #(IsDedekindDomain.primesOverFinset p (𝓞 K)) ≤ Module.finrank ℚ K :=
  calc
    #(IsDedekindDomain.primesOverFinset p (𝓞 K)) = ∑ _q : p.primesOver (𝓞 K), 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K), Set.ncard_coe_finset]
    _ ≤ ∑ q : p.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
      Finset.sum_le_sum fun q _ ↦ Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Ideal.ramificationIdx_pos q.1 ℤ).ne'
          (Ideal.inertiaDeg_pos q.1 ℤ).ne')
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
    _ = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K

/-- Every prime factor of a nonzero ideal `I` of `𝓞 K` with `absNorm I = p ^ k` (`p` prime)
belongs to `primesOverFinset (span {p}) (𝓞 K)`. -/
theorem mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_prime_pow
    (K : Type*) [Field K] [NumberField K] {p k : ℕ} [Fact p.Prime] {I P : Ideal (𝓞 K)}
    (hI : Ideal.absNorm I = p ^ k) (hP : P ∈ normalizedFactors I) :
    P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) := by
  have hp : p.Prime := Fact.out
  have hp_span_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [hp.ne_zero]
  have _ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime p
  have hP_prime : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
  have hP_ne : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
  have _ : NeZero P := ⟨hP_ne⟩
  have hq_prime : (Ideal.absNorm (Ideal.under ℤ P)).Prime := Nat.absNorm_under_prime P
  have hq_dvd_P : Ideal.absNorm (Ideal.under ℤ P) ∣ Ideal.absNorm P :=
    Int.absNorm_under_dvd_absNorm P
  have hP_dvd_I : Ideal.absNorm P ∣ p ^ k := by
    obtain ⟨C, hC⟩ := dvd_of_mem_normalizedFactors hP
    exact ⟨Ideal.absNorm C, by rw [← map_mul, ← hC, hI]⟩
  have hq_eq_p : Ideal.absNorm (Ideal.under ℤ P) = p := by
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans hq_dvd_P hP_dvd_I)
    rcases j with _ | j
    · rw [pow_zero] at hj
      exact absurd hj hq_prime.ne_one
    · have hp_dvd_q : p ∣ Ideal.absNorm (Ideal.under ℤ P) := by
        rw [hj]
        exact dvd_pow_self p (Nat.succ_ne_zero j)
      exact ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hp_dvd_q).symm
  have hunder : Ideal.under ℤ P = Ideal.span {(p : ℤ)} := by
    rw [← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ P), hq_eq_p]
  rw [IsDedekindDomain.mem_primesOverFinset_iff hp_span_ne]
  exact ⟨hP_prime, ⟨hunder.symm⟩⟩

/-- At a rational prime `p`, `idealNormArith K p` equals the number of prime ideals above `p`
with residual degree `inertiaDeg = 1`. -/
theorem idealNormArith_prime_eq (K : Type*) [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] :
    idealNormArith K p =
      (#((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).filter
        fun P ↦ P.inertiaDeg ℤ = 1) : ℤ) := by
  have hp : p.Prime := Fact.out
  have hp_span_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simp [hp.ne_zero]
  have _ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  rw [idealNormArith_apply_of_pos K hp.pos]
  congr 1
  set S_fin := (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).filter
    fun P ↦ P.inertiaDeg ℤ = 1
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨I, ?_⟩
      invFun := fun ⟨P, hP⟩ ↦ ⟨P, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- If `absNorm I = p`, then `normalizedFactors I` has a single element `I` itself!
    have hI_ne : I ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by rw [hI]; exact hp.ne_zero)
    have hprod := Ideal.prod_normalizedFactors_eq_self hI_ne
    have hcard_one : (normalizedFactors I).card = 1 := by
      have hnorm_prod : ((normalizedFactors I).map Ideal.absNorm).prod = p := by
        calc
          ((normalizedFactors I).map Ideal.absNorm).prod
              = Ideal.absNorm (normalizedFactors I).prod :=
                Multiset.prod_hom (normalizedFactors I) Ideal.absNorm
          _ = Ideal.absNorm I := congr_arg Ideal.absNorm hprod
          _ = p := hI
      by_contra hne1
      rcases Nat.eq_zero_or_pos (normalizedFactors I).card with h0 | hpos
      · rw [Multiset.card_eq_zero] at h0
        rw [h0, Multiset.map_zero, Multiset.prod_zero] at hnorm_prod
        exact hp.ne_one hnorm_prod.symm
      · have hge2 : 2 ≤ (normalizedFactors I).card := by omega
        obtain ⟨P, hP⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        have hpos_er : 0 < ((normalizedFactors I).erase P).card := by
          have her : ((normalizedFactors I).erase P).card + 1 = (normalizedFactors I).card :=
            Multiset.card_erase_add_one hP
          omega
        obtain ⟨Q, hQ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_er
        have hdecomp : normalizedFactors I = P ::ₘ Q ::ₘ ((normalizedFactors I).erase P).erase Q := by
          rw [Multiset.cons_erase hQ, Multiset.cons_erase hP]
        rw [hdecomp, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
          at hnorm_prod
        have hP_gt1 : 1 < Ideal.absNorm P := by
          have hP_ne := ne_zero_of_mem_normalizedFactors hP
          have hP_ne1 : Ideal.absNorm P ≠ 1 := by
            intro h1
            rw [Ideal.absNorm_eq_one_iff] at h1
            exact (prime_of_normalized_factor P hP).not_isUnit (Ideal.isUnit_iff.mpr h1)
          have hP_ne0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP_ne
          omega
        have hQ_mem : Q ∈ normalizedFactors I := Multiset.mem_of_mem_erase hQ
        have hQ_gt1 : 1 < Ideal.absNorm Q := by
          have hQ_ne := ne_zero_of_mem_normalizedFactors hQ_mem
          have hQ_ne1 : Ideal.absNorm Q ≠ 1 := by
            intro h1
            rw [Ideal.absNorm_eq_one_iff] at h1
            exact (prime_of_normalized_factor Q hQ_mem).not_isUnit (Ideal.isUnit_iff.mpr h1)
          have hQ_ne0 : Ideal.absNorm Q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hQ_ne
          omega
        have hP_dvd_p : Ideal.absNorm P ∣ p := ⟨Ideal.absNorm Q * _, hnorm_prod.symm⟩
        rcases hp.eq_one_or_self_of_dvd (Ideal.absNorm P) hP_dvd_p with h1 | hself
        · omega
        · rw [hself] at hnorm_prod
          have hmul_ge : 2 * p ≤ p * (Ideal.absNorm Q *
              (Multiset.map Ideal.absNorm (((normalizedFactors I).erase P).erase Q)).prod) := by
            have hrem_pos : 1 ≤
                (Multiset.map Ideal.absNorm (((normalizedFactors I).erase P).erase Q)).prod := by
              refine Nat.one_le_iff_ne_zero.mpr (Multiset.prod_ne_zero ?_)
              rw [Multiset.mem_map]
              rintro ⟨R, hR, hR0⟩
              exact ne_zero_of_mem_normalizedFactors
                (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hR))
                (Ideal.absNorm_eq_zero_iff.mp hR0)
            have hQR_ge : 2 ≤ Ideal.absNorm Q *
                (Multiset.map Ideal.absNorm (((normalizedFactors I).erase P).erase Q)).prod := by
              nlinarith
            nlinarith [hp.pos]
          linarith [hp.pos]
    obtain ⟨P, hP_eq⟩ := Multiset.card_eq_one.mp hcard_one
    have hI_eq_P : I = P := by rw [← hprod, hP_eq, Multiset.prod_singleton]
    have hP_mem_nf : P ∈ normalizedFactors I := by rw [hP_eq]; simp
    have hI_mem_over : I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) := by
      rw [hI_eq_P]
      exact mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_prime_pow K
        (k := 1) (by simpa using hI) hP_mem_nf
    have hover := (IsDedekindDomain.mem_primesOverFinset_iff hp_span_ne (𝓞 K)).mp hI_mem_over
    have _ : I.IsPrime := hover.1
    have _ : I.LiesOver (Ideal.span {(p : ℤ)}) := hover.2
    have hnorm_pow := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) I
    have hspan_norm : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
      simp [Ideal.absNorm_span_singleton]
    rw [hspan_norm, hI] at hnorm_pow
    have hdeg1 : I.inertiaDeg ℤ = 1 :=
      Nat.pow_right_injective hp.one_lt (by simpa using hnorm_pow)
    exact Finset.mem_filter.mpr ⟨hI_mem_over, hdeg1⟩
  · rcases Finset.mem_filter.mp hP with ⟨hP_over, hP_deg⟩
    have hover := (IsDedekindDomain.mem_primesOverFinset_iff hp_span_ne (𝓞 K)).mp hP_over
    have _ : P.IsPrime := hover.1
    have _ : P.LiesOver (Ideal.span {(p : ℤ)}) := hover.2
    have hnorm_pow := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) P
    have hspan_norm : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
      simp [Ideal.absNorm_span_singleton]
    rw [hspan_norm, hP_deg, pow_one] at hnorm_pow
    exact hnorm_pow.symm
  · intro ⟨I, hI⟩; rfl
  · intro ⟨P, hP⟩; rfl

/-- Explicit polynomial-factor sequences `countSeq L` and `invSeq L` for `∏_{d ∈ L} (1 - X^d)⁻¹`
and `∏_{d ∈ L} (1 - X^d)` as `PowerSeries ℤ` coefficients. -/
noncomputable def invPolyPowerSeries : List ℕ → PowerSeries ℤ
  | [] => 1
  | d :: tail => (1 - PowerSeries.X ^ d) * invPolyPowerSeries tail

noncomputable def geomPolyPowerSeries : List ℕ → PowerSeries ℤ
  | [] => 1
  | d :: tail => (PowerSeries.mk fun k ↦ if d ∣ k then 1 else 0) * geomPolyPowerSeries tail

theorem geom_mul_invPolyPowerSeries {L : List ℕ} (hL : ∀ d ∈ L, 1 ≤ d) :
    geomPolyPowerSeries L * invPolyPowerSeries L = 1 := by
  induction L with
  | nil =>
    simp [geomPolyPowerSeries, invPolyPowerSeries]
  | cons d tail ih =>
    have hd : 1 ≤ d := hL d (by simp)
    have htail : ∀ x ∈ tail, 1 ≤ x := fun x hx ↦ hL x (by simp [hx])
    have hsingle : (PowerSeries.mk fun k : ℕ ↦ if d ∣ k then (1 : ℤ) else 0) *
        (1 - PowerSeries.X ^ d) = 1 := by
      ext k
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_one]
      -- In `antidiagonal k`, `PowerSeries.coeff x.2 (X ^ d)` is `1` iff `x.2 = d` (`x.1 = k - d`)
      by_cases hdk : d ≤ k
      · have hmem : (k - d, d) ∈ antidiagonal k := mem_antidiagonal.mpr (Nat.sub_add_cancel hdk)
        rw [Finset.sum_eq_single (k - d, d)]
        · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, ite_true, mul_one]
          have hdvd_iff : d ∣ k - d ↔ d ∣ k := ⟨fun h ↦ by
              obtain ⟨c, hc⟩ := h
              exact ⟨c + 1, by rw [mul_add, mul_one, ← hc, Nat.sub_add_cancel hdk]⟩,
            fun h ↦ Nat.dvd_sub h (dvd_refl d)⟩
          have hk_ne0 : k ≠ 0 := by omega
          simp [hdvd_iff, hk_ne0]
        · intro x hx hx_ne
          have hxd : x.2 ≠ d := by
            intro h2
            apply hx_ne
            have hx_sum : x.1 + x.2 = k := mem_antidiagonal.mp hx
            ext <;> omega
          simp [PowerSeries.coeff_X_pow, hxd]
        · intro hnot; exact absurd hmem hnot
      · have hsum0 : ∑ x ∈ antidiagonal k,
            PowerSeries.coeff x.1 (PowerSeries.mk fun j : ℕ ↦ if d ∣ j then (1 : ℤ) else 0) *
              PowerSeries.coeff x.2 ((PowerSeries.X : PowerSeries ℤ) ^ d) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx_sum : x.1 + x.2 = k := mem_antidiagonal.mp hx
          have hxd : x.2 ≠ d := by omega
          simp [PowerSeries.coeff_X_pow, hxd]
        rw [hsum0, sub_zero]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hndvd : ¬ (d ∣ k) := fun hdv ↦ hdk (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdv)
          simp [hk0, hndvd]
    calc
      geomPolyPowerSeries (d :: tail) * invPolyPowerSeries (d :: tail)
          = ((PowerSeries.mk fun k ↦ if d ∣ k then 1 else 0) * (1 - PowerSeries.X ^ d)) *
              (geomPolyPowerSeries tail * invPolyPowerSeries tail) := by
            dsimp [geomPolyPowerSeries, invPolyPowerSeries]
            ring
      _ = 1 * 1 := by rw [hsingle, ih htail]
      _ = 1 := mul_one 1

theorem sum_abs_coeff_invPolyPowerSeries_le (L : List ℕ) (M : ℕ) :
    ∑ k ∈ Finset.range M, |((PowerSeries.coeff k (invPolyPowerSeries L) : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ L.length := by
  induction L generalizing M with
  | nil =>
    have hle1 : ∑ k ∈ Finset.range M,
        |((PowerSeries.coeff k (1 : PowerSeries ℤ) : ℤ) : ℝ)| ≤ 1 := by
      rcases M with _ | M'
      · simp
      · rw [Finset.sum_range_succ']
        have h0 : ∑ i ∈ Finset.range M',
            |((PowerSeries.coeff (i + 1) (1 : PowerSeries ℤ) : ℤ) : ℝ)| = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp
        rw [h0, zero_add]
        simp
    simpa [invPolyPowerSeries] using hle1
  | cons d tail ih =>
    -- `(1 - X^d) * P` has `k`-th coeff `coeff k P - (if d ≤ k then coeff (k - d) P else 0)`
    have hcoeff : ∀ k : ℕ,
        |((PowerSeries.coeff k (invPolyPowerSeries (d :: tail)) : ℤ) : ℝ)| ≤
          |((PowerSeries.coeff k (invPolyPowerSeries tail) : ℤ) : ℝ)| +
            (if d ≤ k then |((PowerSeries.coeff (k - d) (invPolyPowerSeries tail) : ℤ) : ℝ)|
             else 0) := by
      intro k
      dsimp [invPolyPowerSeries]
      rw [sub_mul, one_mul, map_sub]
      have hshift : PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℤ) ^ d *
          invPolyPowerSeries tail) =
          if d ≤ k then PowerSeries.coeff (k - d) (invPolyPowerSeries tail) else 0 := by
        rw [PowerSeries.coeff_mul]
        by_cases hdk : d ≤ k
        · rw [if_pos hdk, Finset.sum_eq_single (d, k - d)]
          · simp [PowerSeries.coeff_X_pow]
          · intro x hx hne
            have hx_sum : x.1 + x.2 = k := mem_antidiagonal.mp hx
            have hx1 : x.1 ≠ d := fun h1 ↦ hne (by ext <;> omega)
            simp [PowerSeries.coeff_X_pow, hx1]
          · intro hnot
            exact absurd (mem_antidiagonal.mpr (Nat.add_sub_of_le hdk)) hnot
        · rw [if_neg hdk]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx_sum : x.1 + x.2 = k := mem_antidiagonal.mp hx
          have hx1 : x.1 ≠ d := by omega
          simp [PowerSeries.coeff_X_pow, hx1]
      rw [hshift, Int.cast_sub]
      refine le_trans (abs_sub _ _) ?_
      split_ifs <;> simp
    calc
      ∑ k ∈ Finset.range M, |((PowerSeries.coeff k (invPolyPowerSeries (d :: tail)) : ℤ) : ℝ)|
          ≤ ∑ k ∈ Finset.range M,
              (|((PowerSeries.coeff k (invPolyPowerSeries tail) : ℤ) : ℝ)| +
                if d ≤ k then |((PowerSeries.coeff (k - d) (invPolyPowerSeries tail) : ℤ) : ℝ)|
                else 0) :=
            Finset.sum_le_sum fun k _ ↦ hcoeff k
      _ = (∑ k ∈ Finset.range M, |((PowerSeries.coeff k (invPolyPowerSeries tail) : ℤ) : ℝ)|) +
            ∑ k ∈ Finset.range M,
              (if d ≤ k then |((PowerSeries.coeff (k - d) (invPolyPowerSeries tail) : ℤ) : ℝ)|
              else 0) := Finset.sum_add_distrib
      _ ≤ (2 : ℝ) ^ tail.length + (2 : ℝ) ^ tail.length := by
            refine add_le_add (ih M) ?_
            have hbij :
                ∑ k ∈ Finset.range M,
                    (if d ≤ k then
                      |((PowerSeries.coeff (k - d) (invPolyPowerSeries tail) : ℤ) : ℝ)|
                    else 0) =
                  ∑ j ∈ Finset.range (M - d),
                    |((PowerSeries.coeff j (invPolyPowerSeries tail) : ℤ) : ℝ)| := by
              rw [← Finset.sum_filter]
              refine Finset.sum_nbij' (· - d) (· + d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro k hk
                rw [Finset.mem_filter, Finset.mem_range] at hk
                exact Finset.mem_range.mpr (by omega)
              · intro j hj
                rw [Finset.mem_range] at hj
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
              · intro k hk
                rw [Finset.mem_filter] at hk
                omega
              · intro j _
                omega
            rw [hbij]
            exact ih (M - d)
      _ = (2 : ℝ) ^ (d :: tail).length := by simp [pow_succ]; ring

/-- Prime-power ideal counts match `PowerSeries.coeff k (geomPolyPowerSeries L)` for the list `L`
of inertia degrees of prime ideals above `p`. -/
theorem idealNormArith_prime_pow_eq_coeff_geom (K : Type*) [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] :
    ∃ L : List ℕ, L.length ≤ Module.finrank ℚ K ∧ (∀ d ∈ L, 1 ≤ d) ∧
      ∀ k : ℕ, idealNormArith K (p ^ k) = PowerSeries.coeff k (geomPolyPowerSeries L) := by
  have hp : p.Prime := Fact.out
  have hp_span_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simp [hp.ne_zero]
  have _ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  set P_fin := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  let S_full : List (Ideal (𝓞 K)) := P_fin.toList
  have hS_nodup : S_full.Nodup := P_fin.nodup_toList
  have hS_mem : ∀ P ∈ S_full, P ∈ P_fin := fun P hP ↦ Finset.mem_toList.mp hP
  let L : List ℕ := S_full.map fun P ↦ P.inertiaDeg ℤ
  have hL_len : L.length ≤ Module.finrank ℚ K := by
    rw [List.length_map, Finset.length_toList]
    exact card_primesOverFinset_le_finrank K hp_span_ne
  have hL_pos : ∀ d ∈ L, 1 ≤ d := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨P, hP, rfl⟩
    have hover := (IsDedekindDomain.mem_primesOverFinset_iff hp_span_ne (𝓞 K)).mp (hS_mem P hP)
    have _ : P.IsPrime := hover.1
    exact Ideal.inertiaDeg_pos P ℤ
  refine ⟨L, hL_len, hL_pos, ?_⟩
  -- Prove by induction on `S : List (Ideal (𝓞 K))` (`S.Nodup`, `∀ P ∈ S, P ∈ P_fin`)
  suffices hind : ∀ (S : List (Ideal (𝓞 K))), S.Nodup → (∀ P ∈ S, P ∈ P_fin) →
      ∀ k : ℕ,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k ∧
          ∀ Q ∈ normalizedFactors I, Q ∈ S} : ℤ) =
          PowerSeries.coeff k (geomPolyPowerSeries (S.map fun P ↦ P.inertiaDeg ℤ)) by
    intro k
    rw [idealNormArith_apply_of_pos K (Nat.one_le_pow k p hp.pos),
      ← hind S_full hS_nodup hS_mem k]
    congr 1
    refine Nat.card_congr
      (Equiv.subtypeEquivRight fun I ↦
        ⟨fun hI ↦ ⟨hI, fun Q hQ ↦ Finset.mem_toList.mpr
          (mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_prime_pow K hI hQ)⟩,
        fun h ↦ h.1⟩)
  intro S hnodup hsub
  induction S with
  | nil =>
    intro k
    rw [List.map_nil, geomPolyPowerSeries]
    by_cases hk : k = 0
    · subst hk
      rw [pow_zero]
      have _ : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1 ∧
          ∀ Q ∈ normalizedFactors I, Q ∈ ([] : List (Ideal (𝓞 K)))} :=
        { default := ⟨⊤, Ideal.absNorm_eq_one_iff.mpr rfl,
            fun Q hQ ↦ absurd
              (Ideal.isUnit_iff.mpr (top_unique (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hQ))))
              (prime_of_normalized_factor Q hQ).not_isUnit⟩
          uniq := fun ⟨I, hI1, _⟩ ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI1) }
      rw [Nat.card_unique]
      simp
    · have _ : IsEmpty {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k ∧
          ∀ Q ∈ normalizedFactors I, Q ∈ ([] : List (Ideal (𝓞 K)))} := by
        refine ⟨fun ⟨I, hIk, hQ⟩ ↦ ?_⟩
        have hI_ne : I ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by rw [hIk]; exact pow_ne_zero k hp.ne_zero)
        have hI_ne_top : I ≠ ⊤ := by
          intro htop
          rw [htop, Ideal.absNorm_eq_one_iff.mpr rfl] at hIk
          exact hk (Nat.pow_right_injective hp.one_lt (by simpa using hIk.symm))
        have hprod := Ideal.prod_normalizedFactors_eq_self hI_ne
        have hnf_empty : normalizedFactors I = 0 :=
          Multiset.eq_zero_of_forall_notMem fun Q hmem ↦ List.not_mem_nil (hQ Q hmem)
        rw [hnf_empty, Multiset.prod_zero, Ideal.one_eq_top] at hprod
        exact hI_ne_top hprod.symm
      rw [Nat.card_of_isEmpty]
      simp [hk]
  | cons P tail ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hP_not_mem, htail_nodup⟩
    have hP_in : P ∈ P_fin := hsub P (by simp)
    have htail_sub : ∀ Q ∈ tail, Q ∈ P_fin := fun Q hQ ↦ hsub Q (by simp [hQ])
    have hoverP := (IsDedekindDomain.mem_primesOverFinset_iff hp_span_ne (𝓞 K)).mp hP_in
    have _ : P.IsPrime := hoverP.1
    have _ : P.LiesOver (Ideal.span {(p : ℤ)}) := hoverP.2
    have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_span_ne P
    have hP_max : P.IsMaximal := Ideal.IsPrime.isMaximal hoverP.1 hP_ne
    have hP_prime_ufm : Prime P := Ideal.prime_of_isPrime hP_ne hoverP.1
    let d : ℕ := P.inertiaDeg ℤ
    have hd_pos : 1 ≤ d := Ideal.inertiaDeg_pos P ℤ
    have hP_norm : Ideal.absNorm P = p ^ d := by
      have h := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) P
      have hsp : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
        simp [Ideal.absNorm_span_singleton]
      rw [hsp] at h
      exact h.symm
    intro k
    rw [List.map_cons, geomPolyPowerSeries, PowerSeries.coeff_mul]
    -- Rewrite the RHS sum over `antidiagonal k` using `ih`
    have hrhs_eq :
        ∑ x ∈ antidiagonal k,
            PowerSeries.coeff x.1 (PowerSeries.mk fun m ↦ if d ∣ m then (1 : ℤ) else 0) *
              PowerSeries.coeff x.2
                (geomPolyPowerSeries (List.map (fun Q ↦ Q.inertiaDeg ℤ) tail)) =
          ∑ e ∈ Finset.range (k / d + 1),
            (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = p ^ (k - e * d) ∧
              ∀ Q ∈ normalizedFactors J, Q ∈ tail} : ℤ) := by
      have hcongr_ih :
          ∑ x ∈ antidiagonal k,
              PowerSeries.coeff x.1 (PowerSeries.mk fun m ↦ if d ∣ m then (1 : ℤ) else 0) *
                PowerSeries.coeff x.2
                  (geomPolyPowerSeries (List.map (fun Q ↦ Q.inertiaDeg ℤ) tail)) =
            ∑ x ∈ antidiagonal k,
              PowerSeries.coeff x.1 (PowerSeries.mk fun m ↦ if d ∣ m then (1 : ℤ) else 0) *
                (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = p ^ x.2 ∧
                  ∀ Q ∈ normalizedFactors J, Q ∈ tail} : ℤ) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← ih htail_nodup htail_sub x.2]
      rw [hcongr_ih]
      -- Filter `antidiagonal k` to `d ∣ x.1`, which bijects with `e ∈ range (k / d + 1)` via `x.1 = e * d`
      simp only [PowerSeries.coeff_mk, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun x ↦ x.1 / d) (fun e ↦ (e * d, k - e * d)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, mem_antidiagonal] at hx
        have hle : x.1 / d ≤ k / d := Nat.div_le_div_right (by omega)
        exact Finset.mem_range.mpr (by omega)
      · intro e he
        have he_le : e ≤ k / d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        have hed_le : e * d ≤ k := le_trans (Nat.mul_le_mul_right d he_le) (Nat.div_mul_le_self k d)
        exact Finset.mem_filter.mpr
          ⟨mem_antidiagonal.mpr (Nat.add_sub_of_le hed_le), ⟨e, mul_comm e d⟩⟩
      · intro x hx
        rw [Finset.mem_filter, mem_antidiagonal] at hx
        have hmul : x.1 / d * d = x.1 := Nat.div_mul_cancel hx.2
        ext <;> omega
      · intro e _
        exact Nat.mul_div_cancel e hd_pos
      · intro x hx
        rw [Finset.mem_filter, mem_antidiagonal] at hx
        have hmul : x.1 / d * d = x.1 := Nat.div_mul_cancel hx.2
        have h2 : k - x.1 / d * d = x.2 := by omega
        rw [h2]
    rw [hrhs_eq, ← Nat.cast_sum]
    congr 1
    -- Use `Nat.card_sigma` on `Finset.range (k / d + 1)`
    have _ : ∀ e : {e : ℕ // e ∈ Finset.range (k / d + 1)},
        Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = p ^ (k - e.1 * d) ∧
          ∀ Q ∈ normalizedFactors J, Q ∈ tail} := fun e ↦
      ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (p ^ (k - e.1 * d))).subset
        fun _ h ↦ h.1).to_subtype
    have hsigma :
        ∑ e ∈ Finset.range (k / d + 1),
            Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = p ^ (k - e * d) ∧
              ∀ Q ∈ normalizedFactors J, Q ∈ tail} =
          Nat.card (Σ e : {e : ℕ // e ∈ Finset.range (k / d + 1)},
            {J : Ideal (𝓞 K) // Ideal.absNorm J = p ^ (k - e.1 * d) ∧
              ∀ Q ∈ normalizedFactors J, Q ∈ tail}) := by
      rw [Nat.card_sigma]
      exact (Finset.sum_coe_sort (Finset.range (k / d + 1)) _).symm
    rw [hsigma]
    refine Nat.card_congr
      { toFun := fun ⟨I, hIk, hI_mem⟩ ↦ ?_
        invFun := fun ⟨⟨e, he⟩, ⟨J, hJk, hJ_mem⟩⟩ ↦ ?_
        left_inv := ?_
        right_inv := ?_ }
    · -- Decompose `I = P ^ e * J` where `e = (normalizedFactors I).count P`
      let e : ℕ := (normalizedFactors I).count P
      let J : Ideal (𝓞 K) := ((normalizedFactors I).filter (· ≠ P)).prod
      have hI_ne : I ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by rw [hIk]; exact pow_ne_zero k hp.ne_zero)
      have hsplit_ms : normalizedFactors I = Multiset.replicate e P +
          (normalizedFactors I).filter (· ≠ P) := by
        ext Q
        rw [Multiset.count_add, Multiset.count_replicate]
        by_cases hQP : P = Q
        · subst hQP; simp [e]
        · have hne : Q ≠ P := Ne.symm hQP
          simp [hQP, hne]
      have hI_eq : I = P ^ e * J := by
        conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI_ne, hsplit_ms]
        rw [Multiset.prod_add, Multiset.prod_replicate]
      have hnorm_eq : p ^ k = p ^ (e * d) * Ideal.absNorm J := by
        rw [← hIk, hI_eq, map_mul, map_pow, hP_norm, ← pow_mul, mul_comm d e]
      have hed_le : e * d ≤ k := by
        have hdvd : p ^ (e * d) ∣ p ^ k := ⟨Ideal.absNorm J, hnorm_eq⟩
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
      have he_mem : e ∈ Finset.range (k / d + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd_pos).mpr hed_le))
      have hJ_norm : Ideal.absNorm J = p ^ (k - e * d) := by
        have h1 : p ^ (e * d) * Ideal.absNorm J = p ^ (e * d) * p ^ (k - e * d) := by
          rw [← hnorm_eq, ← pow_add, Nat.add_sub_of_le hed_le]
        exact mul_left_cancel₀ (pow_ne_zero (e * d) hp.ne_zero) h1
      have hJ_nf_mem : ∀ Q ∈ normalizedFactors J, Q ∈ tail := by
        intro Q hQ_J
        have hQ_dvd_J : Q ∣ J := dvd_of_mem_normalizedFactors hQ_J
        have hQ_prime : Prime Q := prime_of_normalized_factor Q hQ_J
        -- Since `J = ((normalizedFactors I).filter (· ≠ P)).prod`, `Q` divides some `R ∈ filter`
        obtain ⟨R, hR_mem, hQ_dvd_R⟩ := hQ_prime.exists_mem_multiset_dvd hQ_dvd_J
        rw [Multiset.mem_filter] at hR_mem
        have hR_prime : Prime R := prime_of_normalized_factor R hR_mem.1
        have hQ_max : Q.IsMaximal :=
          Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hQ_prime) (ne_zero_of_mem_normalizedFactors hQ_J)
        have hR_le_Q : R ≤ Q := Ideal.dvd_iff_le.mp hQ_dvd_R
        have hR_eq_Q : R = Q :=
          (Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hR_prime)
            (ne_zero_of_mem_normalizedFactors hR_mem.1)).eq_of_le hQ_max.ne_top hR_le_Q
        subst hR_eq_Q
        rcases List.mem_cons.mp (hI_mem R hR_mem.1) with rfl | htail
        · exact absurd rfl hR_mem.2
        · exact htail
      exact ⟨⟨e, he_mem⟩, ⟨J, hJ_norm, hJ_nf_mem⟩⟩
    · have he_le : e ≤ k / d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      have hed_le : e * d ≤ k := le_trans (Nat.mul_le_mul_right d he_le) (Nat.div_mul_le_self k d)
      refine ⟨P ^ e * J, ?_, ?_⟩
      · rw [map_mul, map_pow, hP_norm, hJk, ← pow_mul, mul_comm d e, ← pow_add,
          Nat.add_sub_of_le hed_le]
      · intro Q hQ
        have hQ_prime : Prime Q := prime_of_normalized_factor Q hQ
        have hQ_dvd : Q ∣ P ^ e * J := dvd_of_mem_normalizedFactors hQ
        rcases hQ_prime.dvd_or_dvd hQ_dvd with hQP | hQJ
        · have hQP1 : Q ∣ P := hQ_prime.dvd_of_dvd_pow hQP
          have hQ_max : Q.IsMaximal :=
            Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hQ_prime)
              (ne_zero_of_mem_normalizedFactors hQ)
          have hP_eq_Q : P = Q := hP_max.eq_of_le hQ_max.ne_top (Ideal.dvd_iff_le.mp hQP1)
          simp [hP_eq_Q.symm]
        · have hJ_ne : J ≠ ⊥ :=
            mt Ideal.absNorm_eq_zero_iff.mpr (by rw [hJk]; exact pow_ne_zero _ hp.ne_zero)
          rw [← Ideal.prod_normalizedFactors_eq_self hJ_ne] at hQJ
          obtain ⟨R, hR, hQR⟩ := hQ_prime.exists_mem_multiset_dvd hQJ
          have hQ_max : Q.IsMaximal :=
            Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hQ_prime)
              (ne_zero_of_mem_normalizedFactors hQ)
          have hR_max : R.IsMaximal :=
            Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime (prime_of_normalized_factor R hR))
              (ne_zero_of_mem_normalizedFactors hR)
          have hR_eq_Q : R = Q := hR_max.eq_of_le hQ_max.ne_top (Ideal.dvd_iff_le.mp hQR)
          subst hR_eq_Q
          exact List.mem_cons_of_mem P (hJ_mem R hR)
    · rintro ⟨I, hIk, hI_mem⟩
      ext1
      dsimp
      have hI_ne : I ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by rw [hIk]; exact pow_ne_zero k hp.ne_zero)
      have hsplit_ms : normalizedFactors I = Multiset.replicate ((normalizedFactors I).count P) P +
          (normalizedFactors I).filter (· ≠ P) := by
        ext Q
        rw [Multiset.count_add, Multiset.count_replicate]
        by_cases hQP : P = Q
        · subst hQP; simp
        · have hne : Q ≠ P := Ne.symm hQP
          simp [hQP, hne]
      conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self hI_ne, hsplit_ms]
      rw [Multiset.prod_add, Multiset.prod_replicate]
    · rintro ⟨⟨e, he⟩, ⟨J, hJk, hJ_mem⟩⟩
      -- Show `(normalizedFactors (P ^ e * J)).count P = e` and filter `≠ P` gives `J`
      have hJ_ne : J ≠ ⊥ :=
        mt Ideal.absNorm_eq_zero_iff.mpr (by rw [hJk]; exact pow_ne_zero _ hp.ne_zero)
      have hP_not_dvd_J : ¬ (P ∣ J) := by
        intro hPJ
        rw [← Ideal.prod_normalizedFactors_eq_self hJ_ne] at hPJ
        obtain ⟨R, hR, hPR⟩ := hP_prime_ufm.exists_mem_multiset_dvd hPJ
        have hR_max : R.IsMaximal :=
          Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime (prime_of_normalized_factor R hR))
            (ne_zero_of_mem_normalizedFactors hR)
        have hR_eq_P : R = P := hR_max.eq_of_le hP_max.ne_top (Ideal.dvd_iff_le.mp hPR)
        subst hR_eq_P
        exact hP_not_mem (hJ_mem R hR)
      have hcount_eq : (normalizedFactors (P ^ e * J)).count P = e := by
        refine UniqueFactorizationMonoid.count_normalizedFactors_eq
          hP_prime_ufm.irreducible (normalize_eq P) (dvd_mul_right (P ^ e) J) ?_
        intro hdvd_succ
        rw [pow_succ] at hdvd_succ
        have hP_pow_ne : P ^ e ≠ 0 := pow_ne_zero e hP_ne
        have hPJ : P ∣ J := (mul_dvd_mul_iff_left hP_pow_ne).mp hdvd_succ
        exact hP_not_dvd_J hPJ
      have hprod_filter : ((normalizedFactors (P ^ e * J)).filter (· ≠ P)).prod = J := by
        have hne_prod : P ^ e * J ≠ ⊥ := mul_ne_zero (pow_ne_zero e hP_ne) hJ_ne
        have hsplit_ms : normalizedFactors (P ^ e * J) =
            Multiset.replicate ((normalizedFactors (P ^ e * J)).count P) P +
              (normalizedFactors (P ^ e * J)).filter (· ≠ P) := by
          ext Q
          rw [Multiset.count_add, Multiset.count_replicate]
          by_cases hQP : P = Q
          · subst hQP; simp
          · have hne : Q ≠ P := Ne.symm hQP
            simp [hQP, hne]
        have hmul_eq : P ^ e * ((normalizedFactors (P ^ e * J)).filter (· ≠ P)).prod = P ^ e * J := by
          have hrep : (Multiset.replicate ((normalizedFactors (P ^ e * J)).count P) P).prod = P ^ e := by
            rw [hcount_eq, Multiset.prod_replicate]
          calc
            P ^ e * ((normalizedFactors (P ^ e * J)).filter (· ≠ P)).prod
                = (Multiset.replicate ((normalizedFactors (P ^ e * J)).count P) P).prod *
                    ((normalizedFactors (P ^ e * J)).filter (· ≠ P)).prod := by rw [hrep]
            _ = (normalizedFactors (P ^ e * J)).prod := by
                  rw [← Multiset.prod_add, ← hsplit_ms]
            _ = P ^ e * J := Ideal.prod_normalizedFactors_eq_self hne_prod
        exact mul_left_cancel₀ (pow_ne_zero e hP_ne) hmul_eq
      dsimp
      refine Sigma.ext (Subtype.ext hcount_eq) ?_
      refine (Subtype.heq_iff_coe_eq ?_).mpr hprod_filter
      intro X
      dsimp
      rw [hcount_eq]

/-- Uniform `ℓ¹` bound on the prime-power values of the Dirichlet inverse of `idealNormArith K`:
for every prime `p` and every `M : ℕ`, `∑_{k < M} |(a_K⁻¹)(p^k)| ≤ 2^[K : ℚ]`. -/
theorem sum_abs_dirichletInverse_idealNormArith_prime_pow_le
    (K : Type*) [Field K] [NumberField K] :
    let h1 : Invertible (idealNormArith K 1) := (idealNormArith_apply_one K).symm ▸ invertibleOne
    let g_K := ArithmeticFunction.dirichletInverse (idealNormArith K) h1
    ∀ {p : ℕ}, p.Prime → ∀ M : ℕ,
      ∑ k ∈ Finset.range M, |(g_K (p ^ k) : ℝ)| ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  intro h1 g_K p hp M
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, hL_len, hL_pos, hL_eq⟩ := idealNormArith_prime_pow_eq_coeff_geom K (p := p)
  have hinv_eq : ∀ k : ℕ, g_K (p ^ k) = PowerSeries.coeff k (invPolyPowerSeries L) := by
    have hfg : idealNormArith K * g_K = 1 :=
      ArithmeticFunction.self_mul_dirichletInverse (idealNormArith K) h1
    have hgeom_inv := geom_mul_invPolyPowerSeries hL_pos
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hconv1 : ∑ x ∈ antidiagonal k,
          idealNormArith K (p ^ x.1) * g_K (p ^ x.2) = if k = 0 then 1 else 0 := by
        rw [← mul_apply_prime_pow (idealNormArith K) g_K hp k, hfg]
        by_cases hk : k = 0
        · subst hk; simp
        · have hne1 : p ^ k ≠ 1 := (hp.one_lt.trans_le (Nat.le_self_pow hk p)).ne'
          rw [if_neg hk]
          exact ArithmeticFunction.one_apply_ne hne1
      have hconv2 : ∑ x ∈ antidiagonal k,
          idealNormArith K (p ^ x.1) * PowerSeries.coeff x.2 (invPolyPowerSeries L) =
            if k = 0 then 1 else 0 := by
        have hcm := congr_arg (PowerSeries.coeff k) hgeom_inv
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hcm
        simpa [hL_eq] using hcm
      have hsub_zero : ∑ x ∈ antidiagonal k,
          idealNormArith K (p ^ x.1) *
            (g_K (p ^ x.2) - PowerSeries.coeff x.2 (invPolyPowerSeries L)) = 0 := by
        have h0 : (∑ x ∈ antidiagonal k, idealNormArith K (p ^ x.1) * g_K (p ^ x.2)) -
            (∑ x ∈ antidiagonal k,
              idealNormArith K (p ^ x.1) * PowerSeries.coeff x.2 (invPolyPowerSeries L)) = 0 := by
          rw [hconv1, hconv2, sub_self]
        rw [← Finset.sum_sub_distrib] at h0
        rw [← h0]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hmem0 : (0, k) ∈ antidiagonal k := by simp
      rw [← Finset.add_sum_erase _ _ hmem0] at hsub_zero
      have herase0 : ∑ x ∈ (antidiagonal k).erase (0, k),
          idealNormArith K (p ^ x.1) *
            (g_K (p ^ x.2) - PowerSeries.coeff x.2 (invPolyPowerSeries L)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rcases Finset.mem_erase.mp hx with ⟨hx_ne, hx_mem⟩
        have hx_sum : x.1 + x.2 = k := mem_antidiagonal.mp hx_mem
        have hx2_lt : x.2 < k := by
          by_contra hge
          have hx2_eq : x.2 = k := by omega
          have hx1_eq : x.1 = 0 := by omega
          exact hx_ne (Prod.ext hx1_eq hx2_eq)
        rw [ih x.2 hx2_lt, sub_self, mul_zero]
      rw [herase0, add_zero, pow_zero, idealNormArith_apply_one K, one_mul, sub_eq_zero] at hsub_zero
      exact hsub_zero
  calc
    ∑ k ∈ Finset.range M, |(g_K (p ^ k) : ℝ)|
        = ∑ k ∈ Finset.range M, |((PowerSeries.coeff k (invPolyPowerSeries L) : ℤ) : ℝ)| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hinv_eq k]
    _ ≤ (2 : ℝ) ^ L.length := sum_abs_coeff_invPolyPowerSeries_le L M
    _ ≤ (2 : ℝ) ^ Module.finrank ℚ K :=
          pow_le_pow_right₀ (by norm_num) hL_len

end Erdos975

