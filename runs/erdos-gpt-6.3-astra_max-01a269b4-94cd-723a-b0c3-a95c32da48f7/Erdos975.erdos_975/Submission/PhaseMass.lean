import Submission.PrimeBands

/-!
# Prime costs on moduli

For any costs `0 ≤ a p ≤ 2`, their sum on prime divisors of a modulus
is typically large if the prime sum of `a p * ρ(p)/p` is large. We count
edges from a modulus `d` to `p*d`, using multiplicativity at this edge.
-/

noncomputable section
open Filter Finset Polynomial Real

namespace Erdos975

def primeCost (a : ℕ → ℝ) (d : ℕ) : ℝ := ∑ p ∈ d.primeFactors, a p

def primeMass (f : ℤ[X]) (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ N.primesLE, a p * rootWt f p

variable {f : ℤ[X]} {a : ℕ → ℝ} {K ε : ℝ} {d m p N : ℕ}

lemma primeCost_mono (ha : ∀ p : ℕ, p.Prime → 0 ≤ a p) (hd : d ∣ m) (hm : m ≠ 0) :
    primeCost a d ≤ primeCost a m :=
  sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hd hm)
    fun p hp _ => ha p (Nat.prime_of_mem_primeFactors hp)

lemma primeCost_mul (h : p.Coprime d) :
    primeCost a (p*d) = primeCost a p + primeCost a d := by
  rw [primeCost,h.primeFactors_mul,sum_union h.disjoint_primeFactors]; rfl

private lemma mass_insert (hp : p ∈ N.primesLE) (ha : a p ∈ Set.Icc (0 : ℝ) 2) :
    ∑ d ∈ withProp N (fun d => primeCost a d ≤ K) with ¬p ∣ d,
      rootWt f d * (a p * rootWt f p) ≤
    ∑ m ∈ withProp (N^2) (fun m => primeCost a m ≤ K+2) with p ∈ m.primeFactors,
      a p * rootWt f m := by
  obtain ⟨hpN,hp'⟩ := Nat.mem_primesLE.mp hp
  let S := (withProp N (fun d => primeCost a d ≤ K)).filter fun d => ¬p ∣ d
  have hinj : Set.InjOn (p * ·) (↑S : Set ℕ) := fun _ _ _ _ h => Nat.mul_left_cancel hp'.pos h
  calc
    _ = ∑ m ∈ S.image (p * ·), a p * rootWt f m := by
      rw [sum_image hinj]
      refine sum_congr rfl fun d hd => ?_
      have h := (rhoFun_isMultiplicative f).2 (hp'.coprime_iff_not_dvd.mpr (mem_filter.mp hd).2)
      simp only [rhoFun_apply] at h
      simp only [rootWt, Nat.cast_mul, h]; ring
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => mul_nonneg ha.1 (rootWt_nonneg ..)
      intro m hm
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
      obtain ⟨hd,hpd⟩ := mem_filter.mp hd
      obtain ⟨hd,hK⟩ := mem_withProp.mp hd
      obtain ⟨hd₁,hdN⟩ := mem_Icc.mp hd
      have hd' : 0 < p*d := Nat.mul_pos hp'.pos hd₁
      refine mem_filter.mpr ⟨mem_withProp.mpr ⟨mem_Icc.mpr ⟨hd',?_⟩,?_⟩,
        hp'.mem_primeFactors (dvd_mul_right _ _) hd'.ne'⟩
      · rw [sq]; exact Nat.mul_le_mul hpN hdN
      · rw [primeCost_mul (hp'.coprime_iff_not_dvd.mpr hpd), add_comm]
        exact add_le_add hK (by simpa only [primeCost,hp'.primeFactors,sum_singleton] using ha.2)

private lemma mass_insert_sum (ha : ∀ p : ℕ, p.Prime → a p ∈ Set.Icc (0 : ℝ) 2) (hK : 0 ≤ K) :
    ∑ p ∈ N.primesLE, ∑ d ∈ withProp N (fun d => primeCost a d ≤ K) with ¬p ∣ d,
      rootWt f d * (a p * rootWt f p) ≤ (K+2) * logRoots f (N^2) := by
  let T := withProp (N^2) (fun m => primeCost a m ≤ K+2)
  refine (sum_le_sum fun p hp => mass_insert (K := K) hp (ha p (Nat.mem_primesLE.mp hp).2)).trans ?_
  simp_rw [sum_filter (fun m : ℕ => _ ∈ m.primeFactors)]
  rw [sum_comm]
  calc
    _ ≤ ∑ m ∈ T, (K+2) * rootWt f m := by
      refine sum_le_sum fun m hm => ?_
      rw [← sum_filter, ← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (rootWt_nonneg ..)
      exact le_trans (sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
        (fun p hp _ => (ha p (Nat.prime_of_mem_primeFactors hp)).1)) (mem_withProp.mp hm).2
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hm => (mem_withProp.mp hm).1)
        fun _ _ _ => rootWt_nonneg ..

private lemma mass_edge_bound (ha : ∀ p : ℕ, p.Prime → a p ∈ Set.Icc (0 : ℝ) 2) (hK : 0 ≤ K)
    {C : ℝ} (hC : 0 ≤ C) (hρ : ∀ p : ℕ, p.Prime → rootWt f p ≤ C) :
    mass f N (fun d => primeCost a d ≤ K) * (primeMass f a N - K*C) ≤
      (K+2) * logRoots f (N^2) := by
  refine le_trans ?_ (mass_insert_sum ha hK)
  simp_rw [sum_filter (fun d => ¬_ ∣ d)]
  rw [sum_comm, mass, sum_mul]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,hcost⟩ := mem_withProp.mp hd
  have hd' := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hd).1
  rw [← sum_filter, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (rootWt_nonneg ..)
  rw [sub_le_iff_le_add', primeMass,
    ← sum_filter_add_sum_filter_not _ (fun p => p ∣ d)]
  apply add_le_add_left
  calc
    _ ≤ ∑ p ∈ d.primeFactors, a p * C := by
      refine (sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
        (hρ p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2)
        (ha p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).1)).trans ?_
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
        mul_nonneg (ha p (Nat.prime_of_mem_primeFactors hp)).1 hC)
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact (Nat.mem_primesLE.mp hp).2.mem_primeFactors hp' hd'
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hcost hC

/-- A divergence condition on primes forces the sum of the costs of the
prime divisors to diverge in the logarithmic root measure. -/
theorem primeCost_typical (hd : f.natDegree ≠ 0) (hi : Irreducible f) {A : ℕ → ℕ → ℝ}
    (ha : ∀ N p : ℕ, p.Prime → A N p ∈ Set.Icc (0 : ℝ) 2)
    (hA : Tendsto (fun N => primeMass f (A N) N) atTop atTop)
    (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, mass f N (fun d => primeCost (A N) d ≤ K) ≤ ε * log N := by
  obtain ⟨D,hD⟩ := rho_prime_pow_bound f hd hi
  have hρ (p : ℕ) (hp : p.Prime) : rootWt f p ≤ D := by
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    exact le_trans (Nat.cast_le.mpr (by simpa using hD p hp 1 : rho f p ≤ D))
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hp.pos))
  obtain ⟨B,hB,h⟩ := logRoots_le hd hi
  let R := (K+2) * (3*B) / ε
  have hR : 0 < R := by unfold R; positivity
  filter_upwards [hA.eventually_ge_atTop (R + K*D), log_N_atTop.eventually_ge_atTop 1]
    with N hN hN'
  apply (mul_le_mul_iff_left₀ hR).mp
  have ht : logRoots f (N^2) ≤ 3*B * log N := by
    refine (h _).trans ?_
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
    nlinarith
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hN) (mass_nonneg ..)
    _ ≤ _ := mass_edge_bound (ha N) hK (Nat.cast_nonneg _) hρ
    _ ≤ (K+2) * (3*B * log N) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by unfold R; field_simp

end Erdos975
