import Submission.Proof.JointPrivate

/-!
# Signed cofactor indices of private seed sites

The physical coordinate is the actual integer `j ∈ [a, a + x²)`, not its offset
from `a` or its absolute value. The index at the owner `p` is exactly `j / p`.
The *containing interval* is consecutive; the private indices need not be.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Joint.PrivateIndices27
open Finset Real
noncomputable section

/-- The physical sites counted by `Joint.oneRow`. Absent labels own no sites. -/
def sites (x n : ℕ) (a : ℤ) (p : ℕ) : Finset ℤ :=
  if p ∈ n.primeFactors then (seed x a).filter fun j => p ∣ j.natAbs ∧ hits x n j = 1 else ∅

theorem mem_sites {x n p : ℕ} {a j : ℤ} : j ∈ sites x n a p ↔
    p ∈ n.primeFactors ∧ j ∈ seed x a ∧ p ∣ j.natAbs ∧ hits x n j = 1 := by
  by_cases h : p ∈ n.primeFactors <;> simp [sites, h]

theorem card_sites (x n : ℕ) (a : ℤ) (p : ℕ) :
    ((sites x n a p).card : ℝ) = oneRow x n a p := by
  by_cases h : p ∈ n.primeFactors <;> simp [sites, oneRow, h]

/-- The signed cofactor indices; in particular sites divisible by `p²` are not discarded. -/
def indices (x n : ℕ) (a : ℤ) (p : ℕ) : Finset ℤ :=
  (sites x n a p).image fun j => j / (p : ℤ)

theorem mul_div_of_mem_sites {x n p : ℕ} {a j : ℤ} (hj : j ∈ sites x n a p) :
    (p : ℤ) * (j / p) = j := by
  rw [mul_comm, Int.ediv_mul_cancel (Int.natCast_dvd.mpr (mem_sites.mp hj).2.2.1)]

private theorem div_injOn_sites (x n : ℕ) (a : ℤ) (p : ℕ) :
    Set.InjOn (fun j : ℤ => j / (p : ℤ)) (sites x n a p) := by
  intro j hj k hk he
  exact (mul_div_of_mem_sites hj).symm.trans
    ((congrArg (fun t : ℤ => (p : ℤ) * t) he).trans (mul_div_of_mem_sites hk))

theorem mem_indices {x n p : ℕ} {a t : ℤ} (hp : 0 < p) :
    t ∈ indices x n a p ↔ (p : ℤ) * t ∈ sites x n a p := by
  constructor
  · rintro ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    rwa [mul_div_of_mem_sites hj]
  · intro hj
    exact mem_image.mpr ⟨(p : ℤ) * t, hj, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne')⟩

theorem card_indices (x n : ℕ) (a : ℤ) (p : ℕ) :
    ((indices x n a p).card : ℝ) = oneRow x n a p := by
  rw [indices, card_image_of_injOn (div_injOn_sites x n a p), card_sites]

/-- First lattice index with `a ≤ p*t`, for `0 < p`. -/
def lo (a : ℤ) (p : ℕ) : ℤ := (a - 1) / p + 1

/-- Last lattice index with `p*t < a + x²`, for `0 < p`. -/
def hi (x : ℕ) (a : ℤ) (p : ℕ) : ℤ := (a + (x ^ 2 : ℕ) - 1) / p

theorem mem_index_interval {x p : ℕ} {a t : ℤ} (hp : 0 < p) :
    t ∈ Icc (lo a p) (hi x a p) ↔ (p : ℤ) * t ∈ Ico a (a + (x ^ 2 : ℕ)) := by
  have hp' := Int.natCast_pos.mpr hp
  rw [mem_Icc, mem_Ico, lo, hi, Int.add_one_le_iff, Int.ediv_lt_iff_lt_mul hp',
    Int.le_ediv_iff_mul_le hp', mul_comm t (p : ℤ)]
  omega

theorem indices_subset {x n p : ℕ} {a : ℤ} (hp : 0 < p) :
    indices x n a p ⊆ Icc (lo a p) (hi x a p) := by
  intro t ht
  exact (mem_index_interval hp).mpr (mem_filter.mp (mem_sites.mp ((mem_indices hp).mp ht)).2.1).1

theorem lo_le_hi {x p : ℕ} (a : ℤ) (hp : 0 < p) (hfit : p ≤ x ^ 2) : lo a p ≤ hi x a p := by
  have hp' := Int.natCast_pos.mpr hp
  have h := Int.ediv_mul_le (a - 1) hp'.ne'
  have hfit' : (p : ℤ) ≤ (x ^ 2 : ℕ) := by exact_mod_cast hfit
  rw [lo, hi, Int.le_ediv_iff_mul_le hp', add_mul, one_mul]
  omega

/-- Strict diameter bound for the entire containing interval, including endpoint rounding. -/
theorem span_lt {x p : ℕ} (a : ℤ) (hp : 0 < p) :
    ((hi x a p - lo a p : ℤ) : ℝ) < (x : ℝ) ^ 2 / p := by
  have hp' := Int.natCast_pos.mpr hp
  have h₁ := Int.lt_ediv_add_one_mul_self (a - 1) hp'
  have h₂ := Int.ediv_mul_le (a + (x ^ 2 : ℕ) - 1) hp'.ne'
  have h : (hi x a p - lo a p) * (p : ℤ) < (x ^ 2 : ℕ) := by
    rw [sub_mul, hi, lo]
    omega
  apply (lt_div_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < p)).mpr
  exact_mod_cast h

/-- The completed cube sieve excludes every cube-prefix divisor. Thus an installed
prime dividing a seed site occurs in one of the two summands of `hits`. -/
private theorem mem_hit_union {x n q : ℕ} {a j : ℤ} (hs : j ∈ seed x a)
    (hqn : q ∈ n.primeFactors) (hd : q ∣ j.natAbs) :
    q ∈ (used x n).filter (· ∣ j.natAbs) ∪ (farSet x n).filter (· ∣ j.natAbs) := by
  by_cases hq : x < q
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hqn, hq⟩, hd⟩)
  apply mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hqn⟩, hd⟩)
  apply mem_sdiff.mpr
  refine ⟨?_, fun hc => (mem_filter.mp hs).2.2 q hc hd⟩
  rw [← sqrt_eq_rpow, sqrt_sq x.cast_nonneg, Nat.floor_natCast]
  exact Nat.mem_primesLE.mpr ⟨le_of_not_gt hq, Nat.prime_of_mem_primeFactors hqn⟩

/-- All other installed divisors are excluded, even those above the square cutoff. -/
theorem site_not_dvd {x n p q : ℕ} {a j : ℤ} (hj : j ∈ sites x n a p)
    (hqn : q ∈ n.primeFactors) (hne : q ≠ p) : ¬ (q : ℤ) ∣ j := by
  intro hd
  obtain ⟨hpn, hs, hpd, hh⟩ := mem_sites.mp hj
  have hc := (card_union_le ((used x n).filter (· ∣ j.natAbs))
    ((farSet x n).filter (· ∣ j.natAbs))).trans_eq hh
  exact hne (card_le_one_iff.mp hc (mem_hit_union hs hqn (Int.natCast_dvd.mp hd))
    (mem_hit_union hs hpn hpd))

theorem index_avoids_zero {x n p q : ℕ} {a t : ℤ} (ht : t ∈ indices x n a p)
    (hqn : q ∈ n.primeFactors) (hne : q ≠ p) : ¬ Int.ModEq q t 0 := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
  intro h
  apply site_not_dvd hj hqn hne
  rw [← mul_div_of_mem_sites hj]
  exact dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp h) _

private theorem middle_low {x p : ℕ} (hp : p ∈ middle x) : p ∈ Nat.primesLE x := by
  obtain ⟨hprime, -, hle⟩ := mem_edgeChildren.mp hp
  rw [← sqrt_eq_rpow, sqrt_sq x.cast_nonneg] at hle
  exact Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp hle, hprime⟩

/-- Usable properties of a single row after all primes through `x` are installed. -/
structure RowFacts (x n : ℕ) (a : ℤ) (p : ℕ) : Prop where
  installed : p ∈ n.primeFactors
  recover : ∀ t : ℤ, t ∈ indices x n a p ↔ (p : ℤ) * t ∈ sites x n a p
  count : ((indices x n a p).card : ℝ) = oneRow x n a p
  inside : indices x n a p ⊆ Icc (lo a p) (hi x a p)
  ordered : lo a p ≤ hi x a p
  span : ((hi x a p - lo a p : ℤ) : ℝ) < (x : ℝ) ^ 2 / p
  physical : ∀ j ∈ sites x n a p, (p : ℤ) ∣ j ∧ ∀ q ∈ Nat.primesLE x, q ≠ p → ¬ (q : ℤ) ∣ j
  avoids : ∀ t ∈ indices x n a p, ∀ q ∈ Nat.primesLE x, q ≠ p → ¬ Int.ModEq q t 0

theorem rowFacts_of_installed {x n p : ℕ} (a : ℤ) (hfull : Nat.primesLE x ⊆ n.primeFactors)
    (hp : p ∈ middle x) : RowFacts x n a p := by
  have hlow := middle_low hp
  have hpos := (Nat.prime_of_mem_primesLE hlow).pos
  exact ⟨hfull hlow, fun _ => mem_indices hpos, card_indices .., indices_subset hpos,
    lo_le_hi a hpos ((Nat.le_of_mem_primesLE hlow).trans (Nat.le_self_pow (by decide) x)),
    span_lt a hpos, fun _ hj => ⟨Int.natCast_dvd.mpr (mem_sites.mp hj).2.2.1,
      fun _ hq => site_not_dvd hj (hfull hq)⟩, fun _ ht _ hq => index_avoids_zero ht (hfull hq)⟩

/-- Cover-level entry point. Coverage rules out seed holes; extraction and exact
counting themselves do not need a no-holes or size hypothesis. -/
theorem covered_rows {x n : ℕ} {a : ℤ} (hn : 0 < n) (hfull : ∀ q ∈ Nat.primesLE x, q ∣ n)
    (hc : Sharp.Covered n a (x ^ 2)) : holes x n a = ∅ ∧ ∀ p ∈ middle x, RowFacts x n a p := by
  refine ⟨holes_eq_empty hn hc, fun _ hp => rowFacts_of_installed a (fun {q} hq => ?_) hp⟩
  exact (Nat.prime_of_mem_primesLE hq).mem_primeFactors (hfull q hq) hn.ne'

/- Common physical table, independent second digit at each owner. -/

/-- Physical test: `v q` is the same signed site class on every row using `q`.
The owner digit `d p` bans one lift of the already fixed class `0 mod p`. -/
def keptSites (x n : ℕ) (a : ℤ) (Q : Finset ℕ) (v d : ℕ → ℤ) (p : ℕ) : Finset ℤ :=
  (sites x n a p).filter fun j => (∀ q ∈ Q, ¬ Int.ModEq q j (v q)) ∧
    ¬ Int.ModEq ((p : ℤ) ^ 2) j ((p : ℤ) * d p)

/-- Cofactor test for the same table: `Q` is any finite set of tested labels,
so different cutoffs can reuse `v`. Only the owner's digit is tested directly on `t`. -/
def keptIndices (x n : ℕ) (a : ℤ) (Q : Finset ℕ) (v d : ℕ → ℤ) (p : ℕ) : Finset ℤ :=
  (indices x n a p).filter fun t => (∀ q ∈ Q, ¬ Int.ModEq q ((p : ℤ) * t) (v q)) ∧
    ¬ Int.ModEq p t (d p)

theorem mem_keptIndices {x n p : ℕ} {a t : ℤ} {Q : Finset ℕ} {v d : ℕ → ℤ} :
    t ∈ keptIndices x n a Q v d p ↔ t ∈ indices x n a p ∧
      (∀ q ∈ Q, ¬ Int.ModEq q ((p : ℤ) * t) (v q)) ∧ ¬ Int.ModEq p t (d p) := mem_filter

/-- The second digit in index coordinates corresponds to a single class modulo `p²`
in physical coordinates. This uses multiplication of the *modulus* as well. -/
theorem secondDigit_iff {p : ℕ} (hp : 0 < p) (t b : ℤ) :
    Int.ModEq ((p : ℤ) ^ 2) ((p : ℤ) * t) ((p : ℤ) * b) ↔ Int.ModEq p t b := by
  rw [sq]
  exact ⟨Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr hp.ne'), fun h => h.mul_left'⟩

theorem mem_keptIndices_iff_site {x n p : ℕ} {a t : ℤ} {Q : Finset ℕ} {v d : ℕ → ℤ}
    (hp : 0 < p) : t ∈ keptIndices x n a Q v d p ↔ (p : ℤ) * t ∈ keptSites x n a Q v d p := by
  simp only [mem_keptIndices, keptSites, mem_filter, mem_indices hp, secondDigit_iff hp]

theorem keptIndices_eq_image {x n p : ℕ} {a : ℤ} {Q : Finset ℕ} {v d : ℕ → ℤ} (hp : 0 < p) :
    keptIndices x n a Q v d p = (keptSites x n a Q v d p).image (fun j => j / (p : ℤ)) := by
  ext t
  constructor
  · intro ht
    exact mem_image.mpr ⟨_, (mem_keptIndices_iff_site hp).mp ht,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne')⟩
  · intro ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    rwa [mem_keptIndices_iff_site hp, mul_div_of_mem_sites (mem_filter.mp hj).1]

theorem card_keptIndices {x n p : ℕ} {a : ℤ} {Q : Finset ℕ} {v d : ℕ → ℤ} (hp : 0 < p) :
    (keptIndices x n a Q v d p).card = (keptSites x n a Q v d p).card := by
  rw [keptIndices_eq_image hp]
  exact card_image_of_injOn ((div_injOn_sites x n a p).mono (filter_subset ..))

/-- The pullback of a physical digit at a modulus coprime to the row step.
`p.gcdA q` is a signed Bézout inverse; representatives need not be normalized. -/
def pulled (v : ℕ → ℤ) (p q : ℕ) : ℤ := p.gcdA q * v q

theorem physical_modEq_iff {p q : ℕ} (h : p.Coprime q) (v : ℕ → ℤ) (t : ℤ) :
    Int.ModEq q ((p : ℤ) * t) (v q) ↔ Int.ModEq q t (pulled v p q) := by
  have hunit : Int.ModEq q ((p : ℤ) * p.gcdA q) 1 := by
    have he := Nat.gcd_eq_gcd_ab p q
    rw [h.gcd_eq_one, Nat.cast_one] at he
    exact Int.modEq_iff_dvd.mpr ⟨p.gcdB q, by linarith only [he]⟩
  unfold pulled
  constructor
  · intro he
    calc t = 1 * t := (one_mul _).symm
         _ ≡ ((p : ℤ) * p.gcdA q) * t [ZMOD (q : ℤ)] := hunit.symm.mul_right _
         _ = p.gcdA q * ((p : ℤ) * t) := by ring
         _ ≡ p.gcdA q * v q [ZMOD (q : ℤ)] := he.mul_left _
  · intro he
    calc (p : ℤ) * t ≡ (p : ℤ) * (p.gcdA q * v q) [ZMOD (q : ℤ)] := he.mul_left _
         _ = ((p : ℤ) * p.gcdA q) * v q := (mul_assoc ..).symm
         _ ≡ 1 * v q [ZMOD (q : ℤ)] := hunit.mul_right _
         _ = v q := one_mul _

/-- All the transported high digits on a middle row are induced by `v`, not
independently supplied per-row data. -/
theorem mem_keptIndices_high {x n p : ℕ} {a t : ℤ} {Q : Finset ℕ} {v d : ℕ → ℤ}
    (hp : p ∈ middle x) (hQ : ∀ q ∈ Q, q.Prime ∧ x < q) :
    t ∈ keptIndices x n a Q v d p ↔ t ∈ indices x n a p ∧
      (∀ q ∈ Q, ¬ Int.ModEq q t (pulled v p q)) ∧ ¬ Int.ModEq p t (d p) := by
  have hlow := middle_low hp
  have hcop (q : ℕ) (hq : q ∈ Q) : p.Coprime q :=
    (Nat.coprime_primes (Nat.prime_of_mem_primesLE hlow) (hQ q hq).1).mpr
      ((Nat.le_of_mem_primesLE hlow).trans_lt (hQ q hq).2).ne
  have he (q : ℕ) (hq : q ∈ Q) := physical_modEq_iff (hcop q hq) v t
  rw [mem_keptIndices]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun hv q hq => mt (he q hq).mpr (hv q hq), fun hv q hq => mt (he q hq).mp (hv q hq)⟩

/-- A common table need only be used on the uninstalled labels in `(x, y]`. -/
def fresh (x n y : ℕ) : Finset ℕ := ((Nat.primesLE y).filter (x < ·)) \ n.primeFactors

/-- Explicit row digit for a completed test: second digit at the owner, inherited
zero at any other installed prime, transported physical digit at a new prime. -/
def indexBan (n p : ℕ) (v d : ℕ → ℤ) (q : ℕ) : ℤ :=
  if q = p then d p else if q ∈ n.primeFactors then 0 else pulled v p q

/-- A finite cutoff test (not a retention estimate). Every prime through `y` has
its displayed missing *index* digit on the same retained row. The table `v` is
shared: a row-specific cutoff does not require row-specific physical digits. -/
theorem kept_avoids_through {x n y p : ℕ} {a : ℤ} (hfull : Nat.primesLE x ⊆ n.primeFactors)
    (hp : p ∈ middle x) (v d : ℕ → ℤ) : ∀ q ∈ Nat.primesLE y,
      ∀ t ∈ keptIndices x n a (fresh x n y) v d p, ¬ Int.ModEq q t (indexBan n p v d q) := by
  have hQ : ∀ q ∈ fresh x n y, q.Prime ∧ x < q := by
    intro q hq
    obtain ⟨hqy, hxp⟩ := mem_filter.mp (mem_sdiff.mp hq).1
    exact ⟨Nat.prime_of_mem_primesLE hqy, hxp⟩
  intro q hqy t ht
  obtain ⟨ht', hv, hd⟩ := (mem_keptIndices_high hp hQ).mp ht
  by_cases he : q = p
  · subst q
    rw [indexBan, if_pos rfl]
    exact hd
  · by_cases hqn : q ∈ n.primeFactors
    · simpa only [indexBan, if_neg he, if_pos hqn] using index_avoids_zero ht' hqn he
    · have hxp : x < q := lt_of_not_ge fun hle =>
        hqn (hfull (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hqy⟩))
      simpa only [indexBan, if_neg he, if_neg hqn] using
        hv q (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hqy, hxp⟩, hqn⟩)

end
end Erdos970.Research.Brun.Edge.Buffer.Joint.PrivateIndices27
