import Submission.PEMean

/-!
# A common prime divisor of all short resonances

For the exponents `m ≤ X` such that `z^m` is close to one, their gcd is
also nearly a period. To obtain polynomial control, take a Bézout identity
and reduce *every* coefficient modulo a single one of these exponents.
When `z` stays away from the roots of unity of order `primorial K`, the gcd
of the squarefree resonant exponents must have a prime divisor larger than `K`.
-/

noncomputable section
namespace ET.PE
open Finset

def gap (z : ℂ) (m : ℕ) : ℝ := ‖z^m - 1‖

lemma gap_nonneg (z : ℂ) (m : ℕ) : 0 ≤ gap z m := norm_nonneg _

lemma gap_add {z : ℂ} (hz : ‖z‖ = 1) (m n : ℕ) :
    gap z (m + n) ≤ gap z m + gap z n := by
  have h : z^(m+n) - 1 = (z^m - 1) * z^n + (z^n - 1) := by rw [pow_add]; ring
  rw [gap, h]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_pow, hz, one_pow, mul_one]
  rfl

lemma gap_le_add {z : ℂ} (hz : ‖z‖ = 1) (m n : ℕ) :
    gap z m ≤ gap z (m + n) + gap z n := by
  have h : (z^m - 1) * z^n = (z^(m+n) - 1) - (z^n - 1) := by rw [pow_add]; ring
  calc
    _ = ‖(z^m - 1) * z^n‖ := by rw [gap, norm_mul, norm_pow, hz, one_pow, mul_one]
    _ ≤ _ := by rw [h]; exact norm_sub_le _ _

lemma gap_mul {z : ℂ} (hz : ‖z‖ = 1) (m k : ℕ) :
    gap z (m * k) ≤ k * gap z m := by
  rw [gap, gap, pow_mul, ← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  simp [norm_pow, hz]

lemma gap_dvd {z : ℂ} (hz : ‖z‖ = 1) {m k : ℕ} (h : m ∣ k) :
    gap z k ≤ k * gap z m := by
  calc
    _ = gap z (m * (k / m)) := by rw [Nat.mul_div_cancel' h]
    _ ≤ ↑(k / m) * gap z m := gap_mul hz _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self k m) (gap_nonneg _ _)

lemma gap_sum {z : ℂ} (hz : ‖z‖ = 1) (s : Finset ℕ) (f : ℕ → ℕ) :
    gap z (∑ n ∈ s, f n) ≤ ∑ n ∈ s, gap z (f n) := by
  induction s using Finset.induction_on with
  | empty => simp [gap]
  | insert n s hn ih =>
    rw [sum_insert hn, sum_insert hn]
    exact (gap_add hz _ _).trans (add_le_add le_rfl ih)

/-- Bounded nonnegative coefficients giving a common divisor modulo `a`. -/
lemma bezout_mod (s : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ g : ℕ, (∀ n ∈ s, g ∣ n) ∧ ∃ c : ℕ → ℕ, (∀ n, c n < a) ∧
      (∑ n ∈ s, n * c n) ≡ g [MOD a] := by
  let f : ℕ → ℤ := fun n ↦ n
  let g := (s.gcd f).toNat
  have hg : (g : ℤ) = s.gcd f := Int.toNat_of_nonneg Finset.Int.finsetGcd_nonneg
  obtain ⟨b, hb⟩ := gcd_eq_sum_mul s f
  have ha₀ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨g, ?_, fun n ↦ (b n % (a : ℤ)).toNat, ?_, ?_⟩
  · intro n hn
    rw [← Int.natCast_dvd_natCast, hg]
    exact gcd_dvd (f := f) hn
  · intro n
    apply (Int.toNat_lt (Int.emod_nonneg _ ha₀)).mpr
    simpa using Int.emod_lt (b n) ha₀
  · apply Int.natCast_modEq_iff.mp
    rw [hg, hb, Nat.cast_sum]
    refine Int.ModEq.sum fun n _ ↦ ?_
    rw [Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ ha₀)]
    exact (Int.mod_modEq _ _).mul_left _

/-- A common divisor is close to resonant with a polynomial loss. -/
lemma common_divisor_near {s : Finset ℕ} {X : ℕ} (hsub : s ⊆ Ioc 0 X) (hne : s.Nonempty)
    {z : ℂ} (hz : ‖z‖ = 1) {v : ℝ} (hv : 0 ≤ v) (hs : ∀ n ∈ s, gap z n ≤ v) :
    ∃ g : ℕ, (∀ n ∈ s, g ∣ n) ∧ gap z g ≤ 2 * (X : ℝ)^3 * v := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ha₀, haX⟩ := mem_Ioc.mp (hsub ha)
  have hX := ha₀.trans_le haX
  have hcard : #s ≤ X := by simpa using card_le_card hsub
  obtain ⟨g, hg, c, hc, hmod⟩ := bezout_mod s ha₀
  have hcX (n : ℕ) : c n ≤ X := (hc n).le.trans haX
  let b := ∑ n ∈ s, n * c n
  have hb : b ≤ X^3 := by
    calc
      _ ≤ ∑ _n ∈ s, X * X := sum_le_sum fun n hn ↦
        Nat.mul_le_mul (mem_Ioc.mp (hsub hn)).2 (hcX n)
      _ = #s * (X * X) := by rw [sum_const, smul_eq_mul]
      _ ≤ X * (X * X) := Nat.mul_le_mul_right _ hcard
      _ = _ := by ring
  have hgapb : gap z b ≤ (X : ℝ)^3 * v := by
    calc
      _ ≤ ∑ n ∈ s, gap z (n * c n) := gap_sum hz _ _
      _ ≤ ∑ _n ∈ s, (X : ℝ) * v := by
        refine sum_le_sum fun n hn ↦ (gap_mul hz n (c n)).trans ?_
        exact mul_le_mul (by exact_mod_cast hcX n) (hs n hn) (gap_nonneg _ _) (by positivity)
      _ = ((#s : ℝ) * X) * v := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := by
        have hx : #s * X ≤ X^3 := by
          calc
            _ ≤ X^2 := by rw [sq]; exact Nat.mul_le_mul_right X hcard
            _ ≤ _ := Nat.pow_le_pow_right hX (by decide)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hv
  refine ⟨g, hg, ?_⟩
  rcases (Nat.le_of_dvd ha₀ (hg a ha)).eq_or_lt with hga | hga
  · rw [hga]
    have h1 : (1 : ℝ) ≤ (X : ℝ)^3 := by exact_mod_cast (one_le_pow₀ (show 1 ≤ X from hX) : 1 ≤ X^3)
    exact (hs a ha).trans (le_mul_of_one_le_left hv (by linarith))
  · have hrem : b % a = g := (show b % a = g % a from hmod).trans (Nat.mod_eq_of_lt hga)
    have hba : g + a * (b / a) = b := by rw [← hrem, Nat.mod_add_div]
    calc
      _ ≤ gap z (g + a * (b / a)) + gap z (a * (b / a)) := gap_le_add hz _ _
      _ ≤ (X : ℝ)^3 * v + (X : ℝ)^3 * v := by
        rw [hba]
        refine add_le_add hgapb ((gap_mul hz _ _).trans ?_)
        exact mul_le_mul (by exact_mod_cast (Nat.div_le_self b a).trans hb) (hs a ha)
          (gap_nonneg _ _) (by positivity)
      _ = _ := by ring

lemma large_prime_factor {g K : ℕ} (hg : Squarefree g) (hnd : ¬ g ∣ primorial K) :
    ∃ q : ℕ, q.Prime ∧ K < q ∧ q ∣ g := by
  have hsub : ¬ g.primeFactors ⊆ (primorial K).primeFactors := by
    intro h
    apply hnd
    have hd := (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero K)).mpr h
    rwa [Nat.prod_primeFactors_of_squarefree hg] at hd
  obtain ⟨q, hq, hn⟩ := Finset.not_subset.mp hsub
  have hp := Nat.prime_of_mem_primeFactors hq
  rw [primeFactors_primorial, Nat.mem_primesLE] at hn
  exact ⟨q, hp, lt_of_not_ge (fun h ↦ hn ⟨h, hp⟩), Nat.dvd_of_mem_primeFactors hq⟩

/-- All resonant squarefree periods at most `X` have a common prime factor `> K`. -/
lemma resonance_prime {X K : ℕ} (hX : 0 < X) {z : ℂ} (hz : ‖z‖ = 1)
    (hfar : 2 * (primorial K : ℝ) < X * gap z (primorial K)) :
    ∃ q : ℕ, q.Prime ∧ K < q ∧
      ∀ m ∈ sieve X, ¬ q ∣ m → 1 / (X : ℝ)^4 ≤ gap z m := by
  let v : ℝ := 1 / (X : ℝ)^4
  let s := (sieve X).filter fun m ↦ gap z m < v
  have hs (m : ℕ) (hm : m ∈ s) : m ∈ sieve X ∧ gap z m < v := mem_filter.mp hm
  suffices h : ∃ q : ℕ, q.Prime ∧ K < q ∧ ∀ m ∈ s, q ∣ m by
    obtain ⟨q, hq, hqK, hq'⟩ := h
    exact ⟨q, hq, hqK, fun m hm hnd ↦ le_of_not_gt fun hlt ↦
      hnd (hq' m (mem_filter.mpr ⟨hm, hlt⟩))⟩
  by_cases hne : s.Nonempty
  · have hsub : s ⊆ Ioc 0 X := fun m hm ↦ (mem_filter.mp (hs m hm).1).1
    obtain ⟨g, hg, hnear⟩ := common_divisor_near hsub hne hz (v := v)
      (by unfold v; positivity) (fun m hm ↦ (hs m hm).2.le)
    obtain ⟨a, ha⟩ := hne
    have hsf := (mem_sieve.mp (hs a ha).1).2.squarefree_of_dvd (hg a ha)
    have hnd : ¬ g ∣ primorial K := by
      intro hd
      apply hfar.not_ge
      calc
        _ ≤ (X : ℝ) * ((primorial K : ℝ) * (2 * (X : ℝ)^3 * v)) :=
          mul_le_mul_of_nonneg_left ((gap_dvd hz hd).trans
            (mul_le_mul_of_nonneg_left hnear (by positivity))) (by positivity)
        _ = 2 * (primorial K : ℝ) := by unfold v; field_simp
    obtain ⟨q, hq, hqK, hqg⟩ := large_prime_factor hsf hnd
    exact ⟨q, hq, hqK, fun m hm ↦ hqg.trans (hg m hm)⟩
  · obtain ⟨q, hqK, hq⟩ := Nat.exists_infinite_primes (K + 1)
    exact ⟨q, hq, hqK, fun m hm ↦ False.elim (hne ⟨m, hm⟩)⟩

/-- Once the multiples of one large prime are excised, no pair is resonant. -/
lemma nonresonant_subfamily {D K : ℕ} (hD : 0 < D) {z : ℂ} (hz : ‖z‖ = 1)
    (hfar : 2 * (primorial K : ℝ) < (D : ℝ)^2 * gap z (primorial K)) :
    ∃ q : ℕ, K < q ∧ ∀ d ∈ withoutFactor (sieve D) q, ∀ e ∈ withoutFactor (sieve D) q,
      1 ≤ gap z (period d e) * (D : ℝ)^8 := by
  obtain ⟨q, hq, hqK, h⟩ := resonance_prime (X := D^2) (by positivity) hz
    (K := K) (by rw [Nat.cast_pow]; exact hfar)
  refine ⟨q, hqK, fun d hd e he ↦ ?_⟩
  obtain ⟨hd, hqd⟩ := mem_filter.mp hd
  obtain ⟨he, hqe⟩ := mem_filter.mp he
  have hm : period d e ∈ sieve (D^2) := mem_sieve.mpr
    ⟨⟨period_pos d e, period_le hd he⟩, period_squarefree d e⟩
  have hnd : ¬ q ∣ period d e := fun hdiv ↦
    ((hq.dvd_mul).mp (hdiv.trans (period_dvd d e))).elim hqd hqe
  have hgap := h _ hm hnd
  rw [Nat.cast_pow, ← pow_mul] at hgap
  exact (div_le_iff₀ (by positivity : 0 < (D : ℝ)^8)).mp hgap

end ET.PE
