import Submission.Base
import Submission.RSmallDef
import Submission.ProdSieve
import Submission.Mixed
import Submission.RSSiftLocal

/-!
# Sifting the switched prime sum

First impose the baseline congruence modulo `V`. The hit set for the upper
sieve is then the set of small primes dividing `(m*r - η) / V`. Squarefree
monomials in these hits are exactly the tests modulo `V*d` in `HitEstimate`,
even if `d` and `V` have common factors. We pay for the number and size of
the sieve coefficients by asking for two extra power-log savings.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Finset Filter Real

/-- Any term actually counted is usable. A prime common to `V` and `m`
would divide `η` by the baseline congruence. A small prime common to `η`
and `m` is prime to `V`, so the baseline would give a forbidden hit. -/
private lemma usable_of_ok {V z r : ℕ} {η m : ℤ} (hη : V.Coprime η.natAbs)
    (hok : ok η m V z r) : Usable V z η m := by
  refine ⟨hη, Nat.coprime_of_dvd ?_, ?_⟩
  · intro q pq hqV hqm
    have ht : (q:ℤ) ∣ m*r - η := (Int.natCast_dvd_natCast.mpr hqV).trans hok.1
    have he := (dvd_sub_right (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hqm) _)).mp ht
    exact pq.coprime_iff_not_dvd.mp (hη.of_dvd_left hqV) (Int.natCast_dvd.mp he)
  · intro q hq hb
    have pq := Nat.prime_of_mem_primesBelow hq
    have hn : ¬ q ∣ V := fun hqV ↦
      pq.coprime_iff_not_dvd.mp (hη.of_dvd_left hqV) (Int.natCast_dvd.mp hb.1)
    have hc : IsCoprime (V:ℤ) (q:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (pq.coprime_iff_not_dvd.mpr hn).symm
    exact hok.2 q hq (hc.mul_dvd hok.1 (dvd_sub (dvd_mul_of_dvd_left hb.2 _) hb.1))

private def hitSet (V z : ℕ) (t : ℤ) : Finset ℕ :=
  (Nat.primesBelow z).filter fun q ↦ (V:ℤ)*q ∣ t

/-- Cancel `V` *before* combining the prime tests. The zero quotient, whose
`primeFactors` is empty, satisfies every test and is treated separately. -/
private lemma hit_iff {V z K d : ℕ} {t : ℤ} (hV : 0 < V) (ht : (V:ℤ) ∣ t)
    (hd : d ∈ monoSet z K) :
    d.primeFactors ⊆ hitSet V z t ↔ (V:ℤ)*d ∣ t := by
  obtain ⟨hsf, hsmall⟩ := (mem_filter.mp hd).2
  constructor
  · obtain ⟨b, rfl⟩ := ht
    intro h
    have hV' : (V:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
    rw [Int.mul_dvd_mul_iff_left hV', Int.natCast_dvd]
    by_cases hb : b.natAbs = 0
    · rw [hb]; exact dvd_zero _
    have hsub : d.primeFactors ⊆ b.natAbs.primeFactors := by
      intro q hq
      have he := (Int.mul_dvd_mul_iff_left hV').mp (mem_filter.mp (h hq)).2
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, Int.natCast_dvd.mp he, hb⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact (prod_dvd_prod_of_subset _ _ (fun p ↦ p) hsub).trans (Nat.prod_primeFactors_dvd _)
  · intro h q hq
    have hp := Nat.mem_primesBelow.mpr ⟨hsmall q hq, Nat.prime_of_mem_primeFactors hq⟩
    have hqd := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)
    exact mem_filter.mpr ⟨hp, (mul_dvd_mul_left _ hqd).trans h⟩

private def Majorizes (z K : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ A : Finset ℕ, (if Disjoint A (Nat.primesBelow z) then (1:ℝ) else 0) ≤
    ∑ d ∈ monoSet z K, w d * (if d.primeFactors ⊆ A then 1 else 0)

/-- Outside the baseline all `V*d` tests vanish, including the one at `d=1`.
Inside it the upper sieve applies pointwise to the hit set. -/
private lemma upper_ok {V z K : ℕ} {w : ℕ → ℝ} (hV : 0 < V) (hw : Majorizes z K w)
    (η m : ℤ) (r : ℕ) :
    (if ok η m V z r then (1:ℝ) else 0) ≤
      ∑ d ∈ monoSet z K, w d * (if (V:ℤ)*d ∣ m*r - η then 1 else 0) := by
  by_cases hb : (V:ℤ) ∣ m*r - η
  · have he : ok η m V z r ↔ Disjoint (hitSet V z (m*r - η)) (Nat.primesBelow z) := by
      rw [disjoint_left]
      exact ⟨fun h _ hq hq' ↦ h.2 _ hq' (mem_filter.mp hq).2,
        fun h ↦ ⟨hb, fun _ hq hh ↦ h (mem_filter.mpr ⟨hq, hh⟩) hq⟩⟩
    rw [if_congr he rfl rfl]
    refine (hw _).trans_eq (sum_congr rfl fun d hd ↦ ?_)
    rw [if_congr (hit_iff hV hb hd) rfl rfl]
  · rw [if_neg (fun h : ok η m V z r ↦ hb h.1)]
    apply le_of_eq
    symm
    refine sum_eq_zero fun d _ ↦ ?_
    have hn : ¬ (V:ℤ)*d ∣ m*r - η := fun h ↦ hb ((dvd_mul_right _ _).trans h)
    rw [if_neg hn, mul_zero]

/-- Sum the pointwise majorant with the nonnegative prime weights and switch
summations. No positivity of individual sieve coefficients is needed. -/
private lemma upper_inner {V z K : ℕ} {w : ℕ → ℝ} (hV : 0 < V) (hw : Majorizes z K w)
    (R l h : ℝ) (η m : ℤ) :
    inner R l h η m V z ≤ ∑ d ∈ monoSet z K, w d *
      (∑ r ∈ strip R l h m.natAbs with (V:ℤ)*d ∣ m*(r:ℕ) - η, log r) := by
  rw [inner, sum_filter]
  calc
    _ ≤ ∑ r ∈ strip R l h m.natAbs, ∑ d ∈ monoSet z K,
        w d * (if (V:ℤ)*d ∣ m*r - η then log r else 0) := by
      refine sum_le_sum fun r hr ↦ ?_
      have hr1 : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr (mem_pr.mp (mem_filter.mp hr).1).1.pos
      simpa only [sum_mul, mul_assoc, ite_mul, one_mul, zero_mul] using
        mul_le_mul_of_nonneg_right (upper_ok hV hw η m r) (log_nonneg hr1)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [sum_filter, mul_sum]

/-- The error terms from `HitEstimate` can be summed with absolute values:
both the number of tests and the maximum coefficient are at most `(log R)^(C*K)`. -/
private lemma weighted_est {z K C A : ℕ} {R M : ℝ} {w F G : ℕ → ℝ}
    (hR : 1 < R) (hz : (z:ℝ) ≤ (log R)^C)
    (hw : ∀ d ∈ monoSet z K, |w d| ≤ (z:ℝ)^K)
    (he : ∀ d ∈ monoSet z K, |F d - M * G d| ≤ R / (log R)^(A + C*K + C*K)) :
    (∑ d ∈ monoSet z K, w d * F d) ≤
      M * (∑ d ∈ monoSet z K, w d * G d) + R / (log R)^A := by
  have hR0 := zero_lt_one.trans hR
  have hlog := log_pos hR
  have hp : (z:ℝ)^K ≤ (log R)^(C*K) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg z) hz K
  have hcard : ((monoSet z K).card:ℝ) ≤ (log R)^(C*K) := by
    apply le_trans _ hp
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [seg, Nat.card_Ioc, Nat.sub_zero]
    exact Nat.floor_le (by positivity)
  have hs : ∀ d ∈ monoSet z K, w d * F d ≤ M * (w d * G d) +
      (log R)^(C*K) * (R / (log R)^(A + C*K + C*K)) := by
    intro d hd
    rw [← sub_le_iff_le_add', mul_left_comm M, ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((hw d hd).trans hp) (he d hd) (abs_nonneg _) (by positivity)
  refine (sum_le_sum hs).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  rw [pow_add, pow_add]
  field_simp

/-- Combine the two `1.001` losses, from the upper sieve and the large Euler factors. -/
private lemma main_term {R t b S P v W : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (hW : 0 ≤ W) (hs : S ≤ 1.001 * P) (hl : b * P ≤ 1.001 / v * W) :
    R * t * b * S ≤ (1.005 * R / v) * (W * t) := by
  calc
    _ ≤ R * t * b * (1.001 * P) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (1.001 * (R*t)) * (b*P) := by ring
    _ ≤ (1.001 * (R*t)) * (1.001 / v * W) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = ((1.001*1.001) * R / v) * (W*t) := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Uniform upper bound for one nonzero cofactor, with either sign. -/
theorem small_inner (hh : HitEstimate) (hl : LocalDens) : SmallInner := by
  intro C A
  obtain ⟨K, _, hupper⟩ := upper_prod
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 ((hupper.and hl).and (eventually_ge_atTop 2))
  refine ⟨Z, ?_⟩
  filter_upwards [hh C K (A + C*K + C*K), eventually_gt_atTop 1] with R hhR hR
  intro z V hz hzR hV hVz η m hη hm l h hl0 hlh
  have hR0 := zero_lt_one.trans hR
  have ht : 0 ≤ width l h m.natAbs := le_max_left _ _
  have hW := Mixed.wt_nonneg z (alignedSet V η z) m.natAbs
  by_cases hu : Usable V z η m
  · obtain ⟨⟨hup, hden⟩, hz2⟩ := hZ z hz
    obtain ⟨hg, hprod⟩ := hden V hV hVz η m hu
    obtain ⟨w, hw, hmaj, hs⟩ := hup (dens V η m) hg
    have he := hhR z V hz2 hzR hV hVz η m hu hm l h hl0 hlh
    refine (upper_inner hV hmaj R l h η m).trans ?_
    refine (weighted_est (A := A) (M := R * width l h m.natAbs * (1/(V.totient:ℝ)))
      (G := fun d ↦ ∏ q ∈ d.primeFactors, dens V η m q) hR hzR hw he).trans ?_
    exact add_le_add (main_term hR0.le ht (by positivity) (Nat.cast_nonneg V) hW hs hprod) le_rfl
  · have hzero : inner R l h η m V z = 0 :=
      sum_eq_zero fun _ hr ↦ absurd (usable_of_ok hη (mem_filter.mp hr).2) hu
    rw [hzero]
    have hlog := log_pos hR
    positivity

end E970.RatCol
