import FormalConjecturesUtil
import Submission.Proof.BudgetClock22

/-!
# A finite lower bound for the rough squarefree totient sum

Group the rough integers by their radical. On a single fiber, the exponents of the
primes give an injection into a finite box, whose reciprocal mass factors into
geometric sums. Their product is bounded by the reciprocal totient of the radical.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Diag10

open Finset UniqueFactorizationMonoid

private lemma prime_geom_le {p : ℕ} (hp : p.Prime) (R : ℕ) :
    (∑ e ∈ Ico 1 (R + 1), (p : ℝ)⁻¹ ^ e) ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hx := inv_lt_one_of_one_lt₀ hp₁
  calc
    _ ≤ (p : ℝ)⁻¹ ^ 1 / (1 - (p : ℝ)⁻¹) :=
      geom_sum_Ico_le_of_lt_one (by positivity) hx
    _ = _ := by
      rw [pow_one]
      field_simp [ne_of_gt (sub_pos.mpr hp₁), ne_of_gt (sub_pos.mpr hx)]

private lemma fiber_le (d R : ℕ) (hd : Squarefree d) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ∈ Icc 1 R ∧ n.primeFactors = d.primeFactors) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 1 / (d.totient : ℝ) := by
  classical
  let code (n : ℕ) (p : d.primeFactors) := n.factorization p.1
  let box := Fintype.piFinset (fun _ : d.primeFactors ↦ Ico 1 (R + 1))
  let weight (k : d.primeFactors → ℕ) := ∏ p : d.primeFactors, (p.1 : ℝ)⁻¹ ^ k p
  have decode (n : ℕ) (hn : n ∈ S) : (∏ p : d.primeFactors, p.1 ^ code n p) = n := by
    obtain ⟨hI, hs⟩ := hS n hn
    rw [prod_coe_sort d.primeFactors (fun p ↦ p ^ n.factorization p), ← hs]
    exact (Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt (mem_Icc.mp hI).1)).symm
  have hinj : Set.InjOn code S := by
    intro n hn m hm h
    calc
      n = ∏ p : d.primeFactors, p.1 ^ code n p := (decode n hn).symm
      _ = ∏ p : d.primeFactors, p.1 ^ code m p := by rw [h]
      _ = m := decode m hm
  have hsub : S.image code ⊆ box := by
    rintro _ hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    apply Fintype.mem_piFinset.mpr
    intro p
    obtain ⟨hI, hs⟩ := hS n hn
    have hp : p.1 ∈ n.primeFactors := hs.symm ▸ p.2
    obtain ⟨hpp, hpn, hn₀⟩ := Nat.mem_primeFactors.mp hp
    apply mem_Ico.mpr
    refine ⟨hpp.factorization_pos_of_dvd hn₀ hpn, ?_⟩
    change n.factorization p.1 < R + 1
    rw [Nat.factorization_def n hpp]
    exact Nat.lt_succ_of_le ((Nat.padicValNat_le_self n).trans (mem_Icc.mp hI).2)
  have hφ : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul d, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self hd.ne_zero.bot_lt, one_mul]
  calc
    (∑ n ∈ S, (n : ℝ)⁻¹) = ∑ k ∈ S.image code, weight k := by
      rw [sum_image hinj]
      refine sum_congr rfl fun n hn ↦ ?_
      have h : (∏ p : d.primeFactors, (p.1 : ℝ) ^ code n p) = n := by
        exact_mod_cast decode n hn
      simp only [weight, inv_pow, prod_inv_distrib, h]
    _ ≤ ∑ k ∈ box, weight k :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ prod_nonneg fun p _ ↦ by positivity
    _ = ∏ p : d.primeFactors, ∑ e ∈ Ico 1 (R + 1), (p.1 : ℝ)⁻¹ ^ e :=
      (prod_univ_sum _ _).symm
    _ ≤ ∏ p : d.primeFactors, ((p.1 : ℝ) - 1)⁻¹ :=
      prod_le_prod (fun p _ ↦ sum_nonneg fun e _ ↦ by positivity)
        (fun p _ ↦ prime_geom_le (Nat.prime_of_mem_primeFactors p.2) R)
    _ = 1 / (d.totient : ℝ) := by
      rw [prod_inv_distrib, one_div, hφ, Nat.cast_prod,
        prod_coe_sort d.primeFactors (fun p ↦ (p : ℝ) - 1)]
      congr 1
      exact prod_congr rfl fun p hp ↦ by rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp), Nat.cast_one]

/-- The rough harmonic mass up to `R` is at most the reciprocal-totient mass of the
squarefree rough integers up to the same `R`. -/
theorem radical_lower (W : ℝ) (R : ℕ) (hW : 0 ≤ W) :
    (∑ n ∈ Icc 1 R with (∀ p ∈ (n : ℕ).primeFactors, W < (p : ℝ)), (n : ℝ)⁻¹) ≤
      ∑ d ∈ Icc 1 R with Squarefree d ∧ (∀ p ∈ (d : ℕ).primeFactors, W < (p : ℝ)),
        1 / (d.totient : ℝ) := by
  classical
  let S := (Icc 1 R).filter fun n : ℕ ↦ ∀ p ∈ n.primeFactors, W < (p : ℝ)
  let D := (Icc 1 R).filter fun d : ℕ ↦ Squarefree d ∧ (∀ p ∈ d.primeFactors, W < (p : ℝ))
  have hmap : ∀ n ∈ S, radical n ∈ D := by
    intro n hn
    obtain ⟨hI, hrough⟩ := mem_filter.mp hn
    have hpos : 0 < n := (mem_Icc.mp hI).1
    have hrpos : 0 < radical n := by
      rw [Nat.radical_eq_prod_primeFactors]
      exact prod_pos fun p hp ↦ by exact_mod_cast hW.trans_lt (hrough p hp)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hrpos,
      (Nat.radical_le_self_iff.mpr hpos.ne').trans (mem_Icc.mp hI).2⟩, squarefree_radical, ?_⟩
    simpa only [Nat.primeFactors_radical] using hrough
  change (∑ n ∈ S, (n : ℝ)⁻¹) ≤ ∑ d ∈ D, 1 / (d.totient : ℝ)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro d hd
  apply fiber_le d R (mem_filter.mp hd).2.1
  intro n hn
  obtain ⟨hnS, rfl⟩ := mem_filter.mp hn
  exact ⟨(mem_filter.mp hnS).1, (Nat.primeFactors_radical n).symm⟩

end Erdos970.Diag10
