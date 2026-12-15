import Submission.AvBilinear
import Submission.Density

/-!
# A prime sum estimate for small moduli

Multiply the tests by a truncated sieve on the primes in `(Z,Q]`. The new
prime sets uniquely encode the two factors, so the synthesis bound applies
and their full-period mean squares factor.
-/

open Finset Real
noncomputable section

namespace Erdos5.Av

private def rho (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

private def xi (p n : ℕ) : ℝ := if p ∣ n then -1 else rho p

private def psi (A : Finset ℕ) (n : ℕ) : ℝ := ∏ p ∈ A, xi p n

private lemma xi_per (p x y : ℕ) (h : x ≡ y [MOD p]) : xi p x = xi p y := by
  simp only [xi, h.dvd_iff (dvd_refl p)]

private lemma xi_sum {p : ℕ} (hp : p.Prime) (w : ℝ → ℝ) :
    ∑ i ∈ range p, w (xi p i) = ((p : ℝ) - 1) * w (rho p) + w (-1) := by
  have hs : ∑ i ∈ range (p - 1), w (xi p (i + 1)) = ∑ _i ∈ range (p - 1), w (rho p) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hn : ¬ p ∣ i + 1 := fun hd => by
      have := Nat.le_of_dvd (Nat.succ_pos i) hd
      omega
    rw [xi, if_neg hn]
  rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.one_lt.le],
    sum_range_succ', hs, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hp.one_lt.le,
    Nat.cast_one]
  simp [xi]

private lemma psi_center {A : Finset ℕ} (ha : Primes A) : Centered A (psi A) := by
  refine Centered.base xi (fun p _ => xi_per p) ?_
  intro p hp
  have h : 0 < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (ha p hp).one_lt)
  have hs := xi_sum (ha p hp) (fun t => t)
  dsimp only [rho] at hs
  rw [mul_div_cancel₀ _ h.ne', add_neg_cancel] at hs
  exact hs

private def meanSq (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x ∈ range (md s), (f x)^2) / (md s : ℝ)

private lemma psi_sq {A : Finset ℕ} (ha : Primes A) :
    meanSq A (psi A) = ∏ p ∈ A, rho p := by
  rw [meanSq, div_eq_iff (Nat.cast_ne_zero.mpr ha.pos.ne'), mul_comm]
  simp_rw [psi, ← prod_pow]
  rw [md, Sift.crt_sum ha (fun p i => xi p i ^ 2)
    (fun p _ x y h => congrArg (· ^ 2) (xi_per p x y h)), Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [xi_sum (ha p hp) (fun t => t ^ 2)]
  have h : 0 < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (ha p hp).one_lt)
  unfold rho
  field_simp
  ring

private lemma sum_blocks (m n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*n), f i = ∑ i ∈ range n, ∑ j ∈ range m, f (j + m*i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp [add_comm]

private lemma meanSq_mul {s u : Finset ℕ} {f g : ℕ → ℝ} (hs : Primes s) (hu : Primes u)
    (hf : Centered s f) (hg : Centered u g) (hd : Disjoint s u) :
    meanSq (s ∪ u) (fun n => f n * g n) = meanSq s f * meanSq u g := by
  have hc : (md u).Coprime (md s) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    exact (Nat.coprime_primes (hu p hp) (hs q hq)).mpr
      (by rintro rfl; exact disjoint_left.mp hd hq hp)
  unfold meanSq
  rw [div_mul_div_comm, show md (s ∪ u) = md s * md u from prod_union hd, Nat.cast_mul]
  congr 1
  rw [sum_blocks, sum_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← Sift.affine_sum hu.pos hc j (fun i => g i ^ 2)
    (fun x y h => congrArg (· ^ 2) (hg.per x y h)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, hf.per (j + md s * i) j (by simp)]

private def band (Q Z : ℕ) := Sift.small Q \ Sift.small Z

private lemma band_mem {Q Z p : ℕ} (h : p ∈ band Q Z) : p.Prime ∧ Z < p ∧ p ≤ Q := by
  obtain ⟨hq, hz⟩ := mem_sdiff.mp h
  obtain ⟨hp, hpq⟩ := Sift.mem_small.mp hq
  exact ⟨hp, lt_of_not_ge fun hle => hz (Sift.mem_small.mpr ⟨hp, hle⟩), hpq⟩

private def sieveSets (Q Z : ℕ) := (band Q Z).powerset.filter fun A => md A ≤ Q^12

private lemma sieve_info {A : Finset ℕ} {Q Z : ℕ} (h : A ∈ sieveSets Q Z) :
    Primes A ∧ (∀ p ∈ A, Z < p ∧ p ≤ Q) ∧ md A ≤ Q^12 := by
  obtain ⟨ha, hq⟩ := mem_filter.mp h
  have hb (p) (hp : p ∈ A) := band_mem (mem_powerset.mp ha hp)
  exact ⟨fun p hp => (hb p hp).1, fun p hp => (hb p hp).2, hq⟩

private def mass (Q Z : ℕ) := ∑ A ∈ sieveSets Q Z, ∏ p ∈ A, rho p

private lemma mass_pos {Q : ℕ} (hq : 0 < Q) (Z : ℕ) : 0 < mass Q Z := by
  have he : ∅ ∈ sieveSets Q Z := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simpa only [md, prod_empty] using Nat.one_le_pow 12 Q hq⟩
  have hn (A) (h : A ∈ sieveSets Q Z) : 0 ≤ ∏ p ∈ A, rho p := by
    refine prod_nonneg fun p hp => div_nonneg zero_le_one (sub_nonneg.mpr ?_)
    exact Nat.one_le_cast.mpr ((sieve_info h).1 p hp).one_lt.le
  exact lt_of_lt_of_le (by simp : 0 < ∏ p ∈ (∅ : Finset ℕ), rho p) (single_le_sum hn he)

private lemma log_mass {Q Z : ℕ} (hz : 6 ≤ Z) (hq : Z ≤ Q) :
    log Q ≤ 112 * log Z * mass Q Z := by
  have hz' : 1 < Z := by omega
  have hq' : 1 < Q := hz'.trans_le hq
  have h := Sift.mass_lower (F := band Q Z) hq' (show 1 ≤ 3 by decide) (by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := band_mem hp
    exact ⟨h1, hz.trans_lt h2, h3⟩)
  simp only [Nat.cast_one, pow_one] at h
  have hi : Sift.small Z ⊆ Sift.small Q := fun p hp =>
    Sift.mem_small.mpr ⟨(Sift.mem_small.mp hp).1, (Sift.mem_small.mp hp).2.trans hq⟩
  have hd := mul_le_mul_of_nonneg_right h (Sift.den_pos Z).le
  rw [one_mul, mul_assoc, band, Sift.den, prod_sdiff hi] at hd
  change Sift.den Z ≤ 2 * mass Q Z * Sift.den Q at hd
  have hlz := log_natCast_nonneg Z
  have hg := mass_pos hq'.le Z
  have hl := (Sift.den_log hz').1.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  calc
    _ ≤ log Q * (56 * log Z * (2 * mass Q Z * Sift.den Q)) :=
      le_mul_of_one_le_right (log_natCast_nonneg Q) hl
    _ = 112 * log Z * mass Q Z * (log Q * Sift.den Q) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Sift.den_log hq').2

private lemma sieve_prime {Q p : ℕ} (Z : ℕ) (hp : p.Prime) (hq : Q < p) :
    ∑ A ∈ sieveSets Q Z, psi A p = mass Q Z := by
  refine sum_congr rfl fun A hA => prod_congr rfl fun q hq' => ?_
  have hne : p ≠ q := ne_of_gt (((sieve_info hA).2.1 q hq').2.trans_lt hq)
  exact if_neg (fun hd => hne ((hp.dvd_iff_eq ((sieve_info hA).1 q hq').ne_one).mp hd))

private lemma sieve_synthesis {S : Finset (Finset ℕ)} {Q Z : ℕ} (hq : 0 < Q) (hzq : Z ≤ Q)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Z) (f : Finset ℕ → ℕ → ℝ)
    (hf : ∀ s ∈ S, Centered s (f s)) :
    ∑ m ∈ Icc 1 (Q^200), ((∑ s ∈ S, f s m) * ∑ A ∈ sieveSets Q Z, psi A m)^2 ≤
      3 * (Q : ℝ)^200 * ((∑ s ∈ S, meanSq s (f s)) * mass Q Z) := by
  let T := sieveSets Q Z
  let mix (i : Finset ℕ × Finset ℕ) := i.1 ∪ i.2
  let unpack (t : Finset ℕ) := (t.filter (· ≤ Z), t.filter (Z < ·))
  let U := (S ×ˢ T).image mix
  let g (t : Finset ℕ) (n : ℕ) := f (unpack t).1 n * psi (unpack t).2 n
  have low (s) (h : s ∈ S) (p) (hp : p ∈ s) : p ≤ Z :=
    (Nat.le_of_dvd (hs s h).1.pos (dvd_prod_of_mem (fun x => x) hp)).trans (hs s h).2
  have high (A) (ha : A ∈ T) (p) (hp : p ∈ A) : Z < p := ((sieve_info ha).2.1 p hp).1
  have hd (s) (h : s ∈ S) (A) (ha : A ∈ T) : Disjoint s A :=
    disjoint_left.mpr fun p hp hp' => (high A ha p hp').not_ge (low s h p hp)
  have hinv : Set.LeftInvOn unpack mix ↑(S ×ˢ T) := by
    rintro ⟨s,A⟩ h
    obtain ⟨hh,ha⟩ : s ∈ S ∧ A ∈ T := mem_product.mp h
    dsimp only [unpack, mix]
    rw [filter_union, filter_union, filter_true_of_mem (low s hh),
      filter_true_of_mem (high A ha),
      filter_false_of_mem (fun p hp => (high A ha p hp).not_ge),
      filter_false_of_mem (fun p hp => (low s hh p hp).not_gt), union_empty, empty_union]
  have hg (s) (h : s ∈ S) (A) (ha : A ∈ T) :
      g (s ∪ A) = fun n => f s n * psi A n := by
    have e : unpack (s ∪ A) = (s,A) := hinv (show (s,A) ∈ S ×ˢ T from mem_product.mpr ⟨h,ha⟩)
    dsimp only [g]
    rw [e]
  have hb : ∀ t ∈ U, Primes t ∧ md t ≤ Q^13 := by
    intro t ht
    obtain ⟨⟨s,A⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hh,ha⟩ : s ∈ S ∧ A ∈ T := mem_product.mp h
    change Primes (s ∪ A) ∧ md (s ∪ A) ≤ Q^13
    refine ⟨fun p hp => (mem_union.mp hp).elim ((hs s hh).1 p) ((sieve_info ha).1 p), ?_⟩
    rw [md, prod_union (hd s hh A ha), show Q^13 = Q * Q^12 from pow_succ' Q 12]
    exact Nat.mul_le_mul ((hs s hh).2.trans hzq) (sieve_info ha).2.2
  have hc : ∀ t ∈ U, Centered t (g t) := by
    intro t ht
    obtain ⟨⟨s,A⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hh,ha⟩ : s ∈ S ∧ A ∈ T := mem_product.mp h
    change Centered (s ∪ A) (g (s ∪ A))
    rw [hg s hh A ha]
    exact (hf s hh).mul (psi_center (sieve_info ha).1) (hd s hh A ha)
  have hsum (m : ℕ) : ∑ t ∈ U, g t m = (∑ s ∈ S, f s m) * ∑ A ∈ T, psi A m := by
    rw [sum_image hinv.injOn, sum_product, sum_mul_sum]
    refine sum_congr rfl fun s hh => sum_congr rfl fun A ha => ?_
    exact congrFun (hg s hh A ha) m
  have he : ∑ t ∈ U, meanSq t (g t) = (∑ s ∈ S, meanSq s (f s)) * mass Q Z := by
    rw [mass, sum_image hinv.injOn, sum_product, sum_mul_sum]
    refine sum_congr rfl fun s hh => sum_congr rfl fun A ha => ?_
    dsimp only [mix]
    rw [hg s hh A ha, meanSq_mul (hs s hh).1 (sieve_info ha).1 (hf s hh)
      (psi_center (sieve_info ha).1) (hd s hh A ha), psi_sq (sieve_info ha).1]
  have hm : (Q^13)^8 ≤ Q^200 := by rw [← pow_mul]; exact Nat.pow_le_pow_right hq (by decide)
  have h := synthesis (Nat.one_le_pow 13 Q hq) hm hb g hc
  simp_rw [hsum, Nat.cast_pow] at h
  exact h.trans_eq (congrArg (3 * (Q : ℝ)^200 * ·) he)

private lemma prime_moment {S : Finset (Finset ℕ)} {Q Z : ℕ} (hq : 0 < Q) (hzq : Z ≤ Q)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Z) (f : Finset ℕ → ℕ → ℝ)
    (hf : ∀ s ∈ S, Centered s (f s)) :
    ∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, ((∑ s ∈ S, f s p) * mass Q Z)^2 ≤
      3 * (Q : ℝ)^200 * ((∑ s ∈ S, meanSq s (f s)) * mass Q Z) := by
  have hsub : (Ioc (Q^150) (Q^200)).filter Nat.Prime ⊆ Icc 1 (Q^200) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp.pos, (mem_Ioc.mp hi).2⟩
  refine le_trans ?_ (sieve_synthesis hq hzq hs f hf)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  rw [sieve_prime Z hp ((Nat.le_self_pow (by decide : 150 ≠ 0) Q).trans_lt (mem_Ioc.mp hi).1)]

private lemma log_square {Q : ℕ}
    (hpi : (↑(((Ioc (Q^150) (Q^200)).filter Nat.Prime).card) : ℝ) ≤ 4 * (Q:ℝ)^200 / log Q) :
    ∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, (log p)^2 ≤
      4 * (Q : ℝ)^200 / log Q * (200 * log Q)^2 := by
  refine (sum_le_card_nsmul _ _ ((200 * log Q)^2) ?_).trans ?_
  · intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    apply pow_le_pow_left₀ (log_natCast_nonneg _)
    have h := log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (mem_Ioc.mp hi).2)
    simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using h
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hpi (sq_nonneg _)

private lemma constants {X E G L J : ℝ} (he : 0 ≤ E) (hg : 0 < G) (hl : 0 < L)
    (hj : 0 ≤ J) (h : L ≤ 112 * J * G) :
    4 * X / L * (200 * L)^2 * (3 * X * (E * G)) ≤ 1000000000 * X^2 * J * E * G^2 := by
  calc
    _ = 480000 * X^2 * E * G * L := by field_simp; ring
    _ ≤ 480000 * X^2 * E * G * (112 * J * G) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 53760000 * X^2 * J * E * G^2 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Prime sum bound for centered tests supported on moduli at most `Z`. -/
theorem small_est {S : Finset (Finset ℕ)} {Q Z : ℕ} (hz : 6 ≤ Z) (hq : Z ≤ Q)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Z) (f : Finset ℕ → ℕ → ℝ)
    (hf : ∀ s ∈ S, Centered s (f s))
    (hpi : (↑(((Ioc (Q^150) (Q^200)).filter Nat.Prime).card) : ℝ) ≤ 4 * (Q:ℝ)^200 / log Q) :
    (∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p * ∑ s ∈ S, f s p)^2 ≤
       1000000000 * ((Q:ℝ)^200)^2 * log Z * ∑ s ∈ S, (∑ x ∈ range (md s), (f s x)^2) / (md s : ℝ) := by
  have hq' : 1 < Q := by omega
  have hg := mass_pos hq'.le Z
  have hl : 0 < log Q := log_pos (Nat.one_lt_cast.mpr hq')
  have he : 0 ≤ ∑ s ∈ S, meanSq s (f s) :=
    sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hg)).mp
  rw [← mul_pow, sum_mul]
  simp_rw [mul_assoc (log _)]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact (mul_le_mul (log_square hpi) (prime_moment hq'.le hq hs f hf)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    (constants he hg hl (log_natCast_nonneg Z) (log_mass hz hq))

end Erdos5.Av
