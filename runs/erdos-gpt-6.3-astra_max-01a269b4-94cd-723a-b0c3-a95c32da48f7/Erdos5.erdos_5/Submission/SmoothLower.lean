import Submission.Live

/-!
# A lower bound for smooth numbers avoiding small primes

In the short range we count full periods of the coprimality condition. To extend
this range, multiply by one prime from a block with large reciprocal sum, and
bound the number of ways each resulting integer can arise.
-/

open Filter Real Finset

namespace Erdos5.Sift

private lemma coprime_blocks (q k r : ℕ) :
    ((Ico k (k + r*q)).filter q.Coprime).card = r * q.totient := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, ← add_assoc, ← Ico_union_Ico_eq_Ico (Nat.le_add_right k (r*q))
      (Nat.le_add_right _ q), filter_union, card_union_of_disjoint, ih,
      Nat.filter_coprime_Ico_eq_totient, Nat.succ_mul]
    exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive ..)

/-- Below the cutoff, the full periods in the segment already cover at least
half of its length, once `t` is large enough in terms of `P`. -/
private lemma smooth_lower_base {a b : ℝ} (ha : 0 < a) (hab : a < b) (d P : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ v : ℕ, ∀ y : ℝ, (t : ℝ) ≤ y → y ≤ (t : ℝ)^(d+1) →
      (b-a)/2 * y * den P ≤ ((live (smooth (segment a b y) (t^(d+2))) v P).card : ℝ) := by
  let q := ∏ p ∈ small P, p
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (prod_pos fun _ hp => (mem_small.mp hp).1.pos)
  have hden : (q.totient : ℝ) = (q : ℝ) * den P := by
    have hpf : q.primeFactors = small P := Nat.primeFactors_prod fun _ hp => (mem_small.mp hp).1
    have h := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
    rw [hpf] at h
    simpa only [den, one_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod,
      Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * (q : ℝ) / (b-a)))]
    with t htb htq v y hty hy
  have hy0 := (Nat.cast_nonneg t).trans hty
  have hz : b*y ≤ (↑(t^(d+2) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, pow_succ']
    exact mul_le_mul htb hy hy0 (Nat.cast_nonneg t)
  let r := ⌊(b-a)*y / q⌋₊
  have hr : (r : ℝ) * q ≤ (b-a)*y :=
    (le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) hy0) hq.le))
  have hr' : (b-a)/2 * y ≤ (r : ℝ) * q := by
    have hlen := (div_le_iff₀ (sub_pos.mpr hab)).mp (htq.trans hty)
    have hlt := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one ((b-a)*y / q))
    dsimp only [r]
    linarith only [hlen, hlt]
  let k := v + (⌊a*y⌋₊+1)
  let H := (Ico k (k+r*q)).filter q.Coprime
  have hH (n) (hn : n ∈ H) : v ≤ n := by
    have : v + (⌊a*y⌋₊+1) ≤ n := (mem_Ico.mp (mem_filter.mp hn).1).1
    omega
  have hsub : H.card ≤ (live (smooth (segment a b y) (t^(d+2))) v P).card := by
    refine card_le_card_of_injOn (fun n => n-v) ?_ ?_
    · intro n hn
      obtain ⟨hi,hc⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      unfold k at hl hu
      have hnle : ((n-v : ℕ) : ℝ) ≤ b*y := calc
        _ ≤ ↑⌊a*y⌋₊ + (r : ℝ)*q := by exact_mod_cast (show n-v ≤ ⌊a*y⌋₊ + r*q by omega)
        _ ≤ _ := by linarith only [hr, Nat.floor_le (mul_nonneg ha.le hy0)]
      change n - v ∈ live (smooth (segment a b y) (t^(d+2))) v P
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, Nat.le_floor hnle⟩,
        Nat.mem_smoothNumbers_of_lt (by omega) (Nat.lt_succ_of_le (Nat.cast_le.mp (hnle.trans hz)))⟩,
        ?_⟩
      intro p hp
      rw [Nat.add_sub_of_le (by omega : v ≤ n)]
      exact (mem_small.mp hp).1.coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp hc p hp)
    · intro n hn m hm he
      have := hH n hn
      have := hH m hm
      dsimp at he
      omega
  have hcount := Nat.cast_le (α := ℝ) |>.mpr hsub
  rw [show H.card = r * q.totient from coprime_blocks .., Nat.cast_mul, hden, ← mul_assoc] at hcount
  exact (mul_le_mul_of_nonneg_right hr' (den_pos P).le).trans hcount

/-- Count incidences with prime divisors larger than `t`. Each integer is counted
at most `m` times, since the product of those divisors is at most `t^m`. -/
private lemma large_prime_incidence {F S : Finset ℕ} {t m : ℕ} (ht : 1 < t)
    (hF : ∀ p ∈ F, t < p ∧ p.Prime) (hS : ∀ n ∈ S, n ≠ 0 ∧ n ≤ t^m) :
    ∑ p ∈ F, ((S.filter (p ∣ ·)).card : ℝ) ≤ S.card * (m : ℝ) := by
  rw [← Nat.cast_sum, ← Nat.cast_mul, Nat.cast_le]
  calc
    _ = ∑ n ∈ S, (F.filter (· ∣ n)).card := by simp_rw [card_filter]; rw [sum_comm]
    _ ≤ ∑ _n ∈ S, m := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn0, hnm⟩ := hS n hn
      let D := F.filter (· ∣ n)
      have hsub : D ⊆ n.primeFactors := by
        intro p hp
        obtain ⟨hpF, hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(hF p hpF).2, hd, hn0⟩
      apply (pow_le_pow_iff_right₀ ht).mp
      calc
        t^D.card = ∏ _p ∈ D, t := by rw [prod_const]
        _ ≤ ∏ p ∈ D, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p hp => (hF p (mem_filter.mp hp).1).1.le)
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
          ((prod_dvd_prod_of_subset _ _ _ hsub).trans n.prod_primeFactors_dvd)
        _ ≤ _ := hnm
    _ = _ := by simp

/-- Multiplication by a prime in `(P,z]` embeds the survivors at scale `y/p`
into the survivors divisible by `p` at scale `y`. -/
private lemma smooth_prime_mul {a b y : ℝ} (ha : 0 < a) (hy : 0 ≤ y)
    {z P p : ℕ} (hp : p.Prime) (hP : P < p) (hz : p ≤ z) :
    ∀ v : ℕ, ∃ u : ℕ, (live (smooth (segment a b (y/p)) z) u P).card ≤
      ((live (smooth (segment a b y) z) v P).filter (p ∣ ·)).card := by
  intro v
  have hqco : (∏ q ∈ small P, q).Coprime p := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
    obtain ⟨hq',hql⟩ := mem_small.mp hq
    exact (Nat.coprime_primes hq' hp).mpr (hql.trans_lt hP).ne
  obtain ⟨x, hx, hxp⟩ := Nat.chineseRemainder hqco v 0
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hxp
  refine ⟨u, ?_⟩
  refine card_le_card_of_injOn (p * ·) ?_ (mul_right_injective₀ hp.ne_zero).injOn
  intro n hn
  obtain ⟨hs, hco⟩ := mem_filter.mp hn
  obtain ⟨hseg, hnz⟩ := mem_filter.mp hs
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hseg' : p*n ∈ segment a b y := by
    rw [mem_segment ha.le hy, Nat.cast_mul, mul_comm (p : ℝ)]
    rwa [mem_segment ha.le (div_nonneg hy hp0.le), ← mul_div_assoc, ← mul_div_assoc,
      div_lt_iff₀ hp0, le_div_iff₀ hp0] at hseg
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hseg', Nat.mul_mem_smoothNumbers
    (Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_of_le hz)) hnz⟩, ?_⟩, Nat.dvd_mul_right ..⟩
  intro q hq
  obtain ⟨hq', hqP⟩ := mem_small.mp hq
  rw [← (hx.add_right (p*n)).dvd_iff (dvd_prod_of_mem (fun t => t) hq), ← mul_add, hq'.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq' hp]
  exact not_or.mpr ⟨(hqP.trans_lt hP).ne, hco q hq⟩

/-- In the long range, all the scales `y/p` lie in the range for exponent `m`.
The reciprocal sum pays for the change of scale. -/
private lemma smooth_lower_step {a b y c : ℝ} {d t m P v : ℕ} (ha : 0 < a) (hc : 0 < c)
    (ht : 1 < t) (hP : P ≤ t) (hb : b ≤ t)
    (hprime : (1 : ℝ)/2 ≤ ∑ p ∈ (Ioc t (t^d)).filter Nat.Prime, 1 / (p : ℝ))
    (ih : ∀ v : ℕ, ∀ u : ℝ, (t : ℝ) ≤ u → u ≤ (t : ℝ)^m →
      c * u * den P ≤ ((live (smooth (segment a b u) (t^(d+2))) v P).card : ℝ))
    (hlo : (t : ℝ)^(d+1) < y) (hhi : y ≤ (t : ℝ)^(m+1)) :
    c / 2 / ↑(m+2 : ℕ) * y * den P ≤
      ((live (smooth (segment a b y) (t^(d+2))) v P).card : ℝ) := by
  let F := (Ioc t (t^d)).filter Nat.Prime
  let S := live (smooth (segment a b y) (t^(d+2))) v P
  have hy : 0 ≤ y := (pow_nonneg (Nat.cast_nonneg t) _).trans hlo.le
  have hF (p) (hp : p ∈ F) : (t < p ∧ p ≤ t^d) ∧ p.Prime := by
    simpa only [F, mem_filter, mem_Ioc] using hp
  have hS (n) (hn : n ∈ S) : n ≠ 0 ∧ n ≤ t^(m+2) := by
    obtain ⟨hseg, hnz⟩ := mem_filter.mp (mem_filter.mp hn).1
    refine ⟨Nat.ne_zero_of_mem_smoothNumbers hnz, Nat.cast_le (α := ℝ) |>.mp ?_⟩
    rw [Nat.cast_pow, pow_succ']
    exact ((mem_segment ha.le hy).mp hseg).2.trans (mul_le_mul hb hhi hy (Nat.cast_nonneg t))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = c * y * den P * (1/2) := by ring
    _ ≤ c * y * den P * ∑ p ∈ F, 1 / (p : ℝ) :=
      mul_le_mul_of_nonneg_left hprime (mul_nonneg (mul_nonneg hc.le hy) (den_pos P).le)
    _ ≤ ∑ p ∈ F, ((S.filter (p ∣ ·)).card : ℝ) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨⟨htp, hpd⟩, hp'⟩ := hF p hp
      have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp'.pos
      have hpz : p ≤ t^(d+2) := hpd.trans (pow_le_pow_right₀ ht.le (Nat.le_add_right d 2))
      have hu : (t : ℝ) ≤ y / p := by
        rw [le_div_iff₀ hp0]
        refine le_trans ?_ hlo.le
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpd) (Nat.cast_nonneg t)
      have hu' : y / p ≤ (t : ℝ)^m := by
        rw [div_le_iff₀ hp0]
        refine hhi.trans ?_
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htp.le) (by positivity)
      rw [show c * y * den P * (1 / (p : ℝ)) = c * (y/p) * den P by ring]
      obtain ⟨w, hw⟩ := smooth_prime_mul ha hy hp' (hP.trans_lt htp) hpz (b := b) v
      exact (ih w (y/p) hu hu').trans (Nat.cast_le.mpr hw)
    _ ≤ _ := large_prime_incidence ht (fun p hp => ⟨(hF p hp).1.1, (hF p hp).2⟩) hS

/-- Smooth survivors in a fixed multiplicative segment have density bounded
below by a constant times `den P`, uniformly in the fixed sieve cutoff `P`. -/
theorem smooth_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) {d : ℕ} (hd : 1 < d)
    (hprime : ∀ᶠ t : ℕ in atTop, (1 : ℝ)/2 ≤
      ∑ p ∈ (Ioc t (t^d)).filter Nat.Prime, 1 / (p : ℝ)) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℕ, ∀ᶠ t : ℕ in atTop, ∀ v : ℕ, ∀ y : ℝ, (t : ℝ) ≤ y → y ≤ (t : ℝ)^m →
      c * y * den P ≤ ((live (smooth (segment a b y) (t^(d+2))) v P).card : ℝ) := by
  induction m with
  | zero =>
    refine ⟨(b-a)/2, half_pos (sub_pos.mpr hab), fun P => ?_⟩
    filter_upwards [smooth_lower_base ha hab d P, eventually_ge_atTop 1] with t hbase ht v y hty hy
    exact hbase v y hty (hy.trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr ht) (Nat.zero_le _)))
  | succ m ih =>
    obtain ⟨c, hc, hi⟩ := ih
    refine ⟨min ((b-a)/2) (c / 2 / ↑(m+2 : ℕ)),
      lt_min (half_pos (sub_pos.mpr hab)) (by positivity), fun P => ?_⟩
    filter_upwards [smooth_lower_base ha hab d P, hi P, hprime, eventually_ge_atTop P,
      eventually_ge_atTop d, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)]
      with t hbase hind hpr hP ht hb v y hty hy
    have hm : Monotone (fun x : ℝ => x * y * den P) := fun _ _ h =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ((Nat.cast_nonneg t).trans hty))
        (den_pos P).le
    rcases le_or_gt y ((t : ℝ)^(d+1)) with h | h
    · exact (hm (min_le_left ..)).trans (hbase v y hty h)
    · exact (hm (min_le_right ..)).trans
        (smooth_lower_step ha hc (hd.trans_le ht) hP hb hpr hind h hy)

end Erdos5.Sift
