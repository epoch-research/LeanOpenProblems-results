import Submission.Base
import Submission.RSmallDef
import Submission.Mixed

/-!
# Local survival in the switched prime variable

The congruence modulo `V` contributes `1/φ(V)`. At every prime below `z`
dividing `V`, the conditional sieve has a `1/q` hit probability, so its
survival factor cancels the corresponding Euler factor of `1/φ(V)`. At the
other primes the survival is exactly that of the mixed model. Only the large
prime divisors of `V` cost us anything.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Finset Filter Topology

private def eFac (q : ℕ) : ℝ := 1 - (q:ℝ)⁻¹

private lemma eFac_pos {q : ℕ} (hq : 1 < q) : 0 < eFac q :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq : (1:ℝ) < q))

private lemma dens_bounds (V : ℕ) (η m : ℤ) {q : ℕ} (hq : q.Prime) :
    0 ≤ dens V η m q ∧ dens V η m q ≤ 1/((q:ℝ)-1) := by
  have h : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hq.one_lt)
  unfold dens
  split
  · exact ⟨le_rfl, by positivity⟩
  split
  · exact ⟨by positivity, one_div_le_one_div_of_le h (sub_le_self _ zero_le_one)⟩
  · exact ⟨by positivity, le_rfl⟩

/-- Prime-by-prime identity, before cancelling the small Euler factors of `φ`. -/
private lemma survival_fac {V z q : ℕ} {η m : ℤ} (hu : Usable V z η m)
    (hq : q ∈ Nat.primesBelow z) :
    1 - dens V η m q = (if q ∣ V then eFac q else 1) *
      mixFac (alignedSet V η z) q m.natAbs := by
  have pq := Nat.prime_of_mem_primesBelow hq
  simp only [dens, mixFac, alignedSet, mem_filter, hq, true_and, Int.natCast_dvd]
  by_cases hV : q ∣ V
  · have hη := pq.coprime_iff_not_dvd.mp (hu.1.of_dvd_left hV)
    have hm := pq.coprime_iff_not_dvd.mp (hu.2.1.of_dvd_left hV)
    simp [hV, hη, hm, eFac, one_div]
  by_cases hη : q ∣ η.natAbs
  · have hm : ¬ q ∣ m.natAbs := fun h ↦
      hu.2.2 q hq ⟨Int.natCast_dvd.mpr hη, Int.natCast_dvd.mpr h⟩
    simp [hV, hη, hm]
  by_cases hm : q ∣ m.natAbs <;> simp [hV, hη, hm]

/-- The equality does not divide by the mixed weight (which can vanish at 2). -/
private lemma survival_prod {V z : ℕ} {η m : ℤ} (hV : 0 < V) (hu : Usable V z η m) :
    1/(V.totient:ℝ) * (∏ q ∈ Nat.primesBelow z, (1 - dens V η m q)) =
      ((∏ q ∈ V.primeFactors with ¬ q < z, (eFac q)⁻¹) / (V:ℝ)) *
        mixWt z (alignedSet V η z) m.natAbs := by
  have hs : (Nat.primesBelow z).filter (· ∣ V) = V.primeFactors.filter (· < z) := by
    ext q
    simp only [mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
    exact ⟨fun h ↦ ⟨⟨h.1.2, h.2, hV.ne'⟩, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1.1⟩, h.1.2.1⟩⟩
  have hf : (∏ q ∈ Nat.primesBelow z, (1 - dens V η m q)) =
      (∏ q ∈ V.primeFactors with q < z, eFac q) * mixWt z (alignedSet V η z) m.natAbs := by
    rw [prod_congr rfl (fun q hq ↦ survival_fac hu hq), prod_mul_distrib,
      ← prod_filter (· ∣ V) eFac, hs]
    rfl
  have he := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors V)
  push_cast at he
  change (V.totient:ℝ) = V * ∏ q ∈ V.primeFactors, eFac q at he
  rw [← prod_filter_mul_prod_filter_not V.primeFactors (· < z)] at he
  have ht : 0 < ∏ q ∈ V.primeFactors with q < z, eFac q :=
    prod_pos fun _ hq ↦ eFac_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).one_lt
  rw [hf, he, prod_inv_distrib, one_div, mul_inv, mul_inv, div_eq_mul_inv]
  calc
    _ = ((∏ q ∈ V.primeFactors with ¬ q < z, eFac q)⁻¹ * (V:ℝ)⁻¹) *
        ((∏ q ∈ V.primeFactors with q < z, eFac q)⁻¹ *
          ((∏ q ∈ V.primeFactors with q < z, eFac q) *
            mixWt z (alignedSet V η z) m.natAbs)) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel_left₀ ht.ne']

/-- When `V ≤ z^k` there are at most `k` distinct prime factors at least `z`, so even
charging each its worst case `(1 - 1/z)⁻¹` gives the required uniform loss. -/
private lemma large_euler (k : ℕ) : ∀ᶠ z : ℕ in atTop, ∀ V : ℕ, 0 < V → V ≤ z^k →
    (∏ q ∈ V.primeFactors with ¬ q < z, (eFac q)⁻¹) ≤ 1.001 := by
  have hi : Tendsto (fun z : ℕ ↦ (z:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto eFac atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hi
    rw [sub_zero] at h
    exact h
  have ht : Tendsto (fun z : ℕ ↦ ((eFac z)⁻¹)^k) atTop (𝓝 1) := by
    simpa only [inv_one, one_pow] using (he.inv₀ one_ne_zero).pow k
  filter_upwards [eventually_gt_atTop 1,
    ht.eventually_le_const (by norm_num : (1:ℝ) < 1.001)] with z hz hb
  intro V hV hVz
  let P := V.primeFactors.filter (fun q ↦ ¬ q < z)
  have hsub : P ⊆ V.primeFactors := filter_subset _ _
  have hzq : ∀ q ∈ P, z ≤ q := fun q hq ↦ le_of_not_gt (mem_filter.mp hq).2
  have hcard : P.card ≤ k := by
    apply (Nat.pow_le_pow_iff_right hz).mp
    have hd : (∏ q ∈ P, q) ∣ V :=
      (prod_dvd_prod_of_subset _ _ (fun q ↦ q) hsub).trans (Nat.prod_primeFactors_dvd V)
    exact (pow_card_le_prod P id z hzq).trans ((Nat.le_of_dvd hV hd).trans hVz)
  have h1 : 1 ≤ (eFac z)⁻¹ := (one_le_inv₀ (eFac_pos hz)).mpr
    (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg z)))
  calc
    _ ≤ ∏ _q ∈ P, (eFac z)⁻¹ := by
      refine prod_le_prod (fun q hq ↦ (inv_pos.mpr (eFac_pos
        (Nat.prime_of_mem_primeFactors (hsub hq)).one_lt)).le) fun q hq ↦ ?_
      apply inv_anti₀ (eFac_pos hz)
      exact sub_le_sub_left (inv_anti₀ (Nat.cast_pos.mpr (zero_lt_one.trans hz))
        (Nat.cast_le.mpr (hzq q hq))) _
    _ = ((eFac z)⁻¹)^P.card := prod_const _
    _ ≤ ((eFac z)⁻¹)^k := pow_le_pow_right₀ h1 hcard
    _ ≤ _ := hb

/-- The conditional marginals are admissible for the upper sieve, and their
survival probability, including the baseline, is bounded by the mixed model. -/
theorem local_dens : LocalDens := by
  filter_upwards [large_euler 2000] with z hz
  intro V hV hVz η m hu
  refine ⟨fun _ hq ↦ dens_bounds V η m (Nat.prime_of_mem_primesBelow hq), ?_⟩
  rw [survival_prod hV hu]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hz V hV hVz)
    (Nat.cast_nonneg _)) (Mixed.wt_nonneg _ _ _)

end E970.RatCol
