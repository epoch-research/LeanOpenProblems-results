import FormalConjecturesUtil

/-!
# Finite transfer from ordinary rough numbers to aligned multiples

For a fixed allowed mark `s`, multiplication by `e*s` is a bijection from
rough positive integers in the scaled interval onto the aligned multiples
with that mark. Summing over marks counts a multiple once for each of its
marks, not necessarily just once.

The local rough counts are inputs; this transfer uses no analytic sieve estimate.
For large prime marks the multiplicity is at most `⌊8B/3⌋` if `m ≤ Q^B`.
For the neutral mark `1`, there is no multiplicity loss or power bound.
-/

namespace Erdos970.MarkedSmall

open Finset

/-- Positive integers in the real interval `(X, Y]` divisible by no member of `F`. -/
noncomputable def roughIoc (F : Finset ℕ) (X Y : ℝ) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊Y⌋₊).filter fun n => ∀ p ∈ F, ¬ p ∣ n

/-- Rough multiples of `e` carrying some allowed mark `s` after division by `e`.
Use `S = {1}` if no prime mark is required. -/
noncomputable def alignedIoc (F : Finset ℕ) (e : ℕ) (S : Finset ℕ) (X Y : ℝ) : Finset ℕ :=
  (roughIoc F X Y).filter fun m => e ∣ m ∧ ∃ s ∈ S, e * s ∣ m

@[simp] theorem mem_roughIoc {F : Finset ℕ} {X Y : ℝ} {n : ℕ} :
    n ∈ roughIoc F X Y ↔ 0 < n ∧ X < n ∧ (n : ℝ) ≤ Y ∧ ∀ p ∈ F, ¬ p ∣ n := by
  by_cases hn : n = 0
  · simp [hn, roughIoc]
  · simp [roughIoc, Nat.floor_lt' hn, Nat.le_floor_iff' hn, Nat.pos_of_ne_zero hn, and_assoc]

@[simp] theorem mem_alignedIoc {F S : Finset ℕ} {e m : ℕ} {X Y : ℝ} :
    m ∈ alignedIoc F e S X Y ↔ m ∈ roughIoc F X Y ∧ e ∣ m ∧ ∃ s ∈ S, e * s ∣ m :=
  mem_filter

/-- Scaling by a positive, `F`-rough integer transports the interval and preserves
roughness in *both* directions. No coprimality between `k` and `n` is required. -/
theorem mul_mem_roughIoc_iff {F : Finset ℕ} {k n : ℕ} {X Y : ℝ}
    (hF : ∀ p ∈ F, p.Prime) (hk : 0 < k) (hkF : ∀ p ∈ F, ¬ p ∣ k) :
    k * n ∈ roughIoc F X Y ↔ n ∈ roughIoc F (X / k) (Y / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : (∀ p ∈ F, ¬ p ∣ k * n) ↔ ∀ p ∈ F, ¬ p ∣ n := by
    constructor
    · exact fun h p hp hd => h p hp (hd.trans (dvd_mul_left n k))
    · intro h p hp hd
      exact ((hF p hp).dvd_mul.mp hd).elim (hkF p hp) (h p hp)
  simp only [mem_roughIoc, Nat.mul_pos_iff_of_pos_left hk, Nat.cast_mul, div_lt_iff₀ hk',
    le_div_iff₀ hk', mul_comm (n : ℝ) k, ha]

/-- For a prescribed mark, scaling is a bijection onto the fibre of aligned multiples
carrying that mark. In particular, `s ∣ e` causes no difficulty. -/
theorem roughIoc_card_eq_card_fibre {F S : Finset ℕ} {e s : ℕ} {X Y : ℝ}
    (hF : ∀ p ∈ F, p.Prime) (he : 0 < e) (heF : ∀ p ∈ F, ¬ p ∣ e)
    (hs : s ∈ S) (hspos : 0 < s) (hsF : ∀ p ∈ F, ¬ p ∣ s) :
    (roughIoc F (X / ((e : ℝ) * s)) (Y / ((e : ℝ) * s))).card =
      ((alignedIoc F e S X Y).filter fun m => e * s ∣ m).card := by
  have hes := Nat.mul_pos he hspos
  have hesF (p : ℕ) (hp : p ∈ F) : ¬ p ∣ e * s :=
    fun h => ((hF p hp).dvd_mul.mp h).elim (heF p hp) (hsF p hp)
  have scale (n : ℕ) : e * s * n ∈ roughIoc F X Y ↔
      n ∈ roughIoc F (X / ((e : ℝ) * s)) (Y / ((e : ℝ) * s)) := by
    simpa only [Nat.cast_mul] using (mul_mem_roughIoc_iff (n := n) hF hes hesF)
  apply card_nbij (fun n => e * s * n)
  · intro n hn
    have hd := dvd_mul_right (e * s) n
    exact mem_filter.mpr ⟨mem_alignedIoc.mpr
      ⟨(scale n).mpr hn, (dvd_mul_right e s).trans hd, s, hs, hd⟩, hd⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hes h
  · intro m hm
    obtain ⟨hm, n, rfl⟩ := mem_filter.mp hm
    exact ⟨n, (scale n).mp (mem_alignedIoc.mp hm).1, rfl⟩

/-- Exact incidence count before using any multiplicity or local lower bound. -/
theorem sum_card_roughIoc_eq_sum_multiplicity {F S : Finset ℕ} {e : ℕ} {X Y : ℝ}
    (hF : ∀ p ∈ F, p.Prime) (he : 0 < e) (heF : ∀ p ∈ F, ¬ p ∣ e)
    (hS : ∀ s ∈ S, 0 < s) (hSF : ∀ s ∈ S, ∀ p ∈ F, ¬ p ∣ s) :
    (∑ s ∈ S, (roughIoc F (X / ((e : ℝ) * s)) (Y / ((e : ℝ) * s))).card) =
      ∑ m ∈ alignedIoc F e S X Y, (S.filter fun s => e * s ∣ m).card := by
  calc
    _ = ∑ s ∈ S, ((alignedIoc F e S X Y).filter fun m => e * s ∣ m).card :=
      sum_congr rfl fun s hs => roughIoc_card_eq_card_fibre hF he heF hs (hS s hs) (hSF s hs)
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun s m : ℕ => e * s ∣ m)

/-- A sum of real local lower bounds transfers to a global count with only the
maximum number of *distinct admissible marks* on one multiple as loss. -/
theorem aligned_transfer {F S : Finset ℕ} {e M : ℕ} {X Y : ℝ} {lower : ℕ → ℝ}
    (hF : ∀ p ∈ F, p.Prime) (he : 0 < e) (heF : ∀ p ∈ F, ¬ p ∣ e)
    (hS : ∀ s ∈ S, 0 < s) (hSF : ∀ s ∈ S, ∀ p ∈ F, ¬ p ∣ s)
    (hlocal : ∀ s ∈ S, lower s ≤ ((roughIoc F (X / ((e : ℝ) * s)) (Y / ((e : ℝ) * s))).card : ℝ))
    (hmult : ∀ m ∈ alignedIoc F e S X Y, (S.filter fun s => e * s ∣ m).card ≤ M) :
    (∑ s ∈ S, lower s) ≤ (M : ℝ) * (alignedIoc F e S X Y).card := by
  have hcount : (∑ s ∈ S, (roughIoc F (X / ((e : ℝ) * s)) (Y / ((e : ℝ) * s))).card) ≤
      M * (alignedIoc F e S X Y).card := by
    rw [sum_card_roughIoc_eq_sum_multiplicity hF he heF hS hSF]
    simpa only [nsmul_eq_mul, Nat.cast_id, mul_comm M] using
      (alignedIoc F e S X Y).sum_le_card_nsmul _ M hmult
  exact (sum_le_sum hlocal).trans (by exact_mod_cast hcount)

/-- The local and global intervals have identical ratio `18/11`, with exactly the
same open-left, closed-right convention. -/
theorem aligned_transfer_18_11 {F S : Finset ℕ} {e M : ℕ} {X : ℝ} {lower : ℕ → ℝ}
    (hF : ∀ p ∈ F, p.Prime) (he : 0 < e) (heF : ∀ p ∈ F, ¬ p ∣ e)
    (hS : ∀ s ∈ S, 0 < s) (hSF : ∀ s ∈ S, ∀ p ∈ F, ¬ p ∣ s)
    (hlocal : ∀ s ∈ S, let T := X / ((e : ℝ) * s)
      lower s ≤ ((roughIoc F T ((18 / 11) * T)).card : ℝ))
    (hmult : ∀ m ∈ alignedIoc F e S X ((18 / 11) * X), (S.filter fun s => e * s ∣ m).card ≤ M) :
    (∑ s ∈ S, lower s) ≤ (M : ℝ) * (alignedIoc F e S X ((18 / 11) * X)).card := by
  apply aligned_transfer hF he heF hS hSF _ hmult
  intro s hs
  simpa only [mul_div_assoc] using hlocal s hs

/-- A uniform local estimate `c * T * V(F)` pays the *sum of reciprocals* of
the admissible marks, with the exact `1/e` and multiplicity factors. -/
theorem aligned_mass_18_11 {F S : Finset ℕ} {e M : ℕ} {X c : ℝ}
    (hF : ∀ p ∈ F, p.Prime) (he : 0 < e) (heF : ∀ p ∈ F, ¬ p ∣ e)
    (hS : ∀ s ∈ S, 0 < s) (hSF : ∀ s ∈ S, ∀ p ∈ F, ¬ p ∣ s)
    (hlocal : ∀ s ∈ S, let T := X / ((e : ℝ) * s)
      c * T * (∏ p ∈ F, (1 - 1 / (p : ℝ))) ≤ ((roughIoc F T ((18 / 11) * T)).card : ℝ))
    (hmult : ∀ m ∈ alignedIoc F e S X ((18 / 11) * X), (S.filter fun s => e * s ∣ m).card ≤ M) :
    c * X / e * (∏ p ∈ F, (1 - 1 / (p : ℝ))) * (∑ s ∈ S, 1 / (s : ℝ)) ≤
      (M : ℝ) * (alignedIoc F e S X ((18 / 11) * X)).card := by
  let V := ∏ p ∈ F, (1 - 1 / (p : ℝ))
  calc
    _ = ∑ s ∈ S, c * (X / ((e : ℝ) * s)) * V := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      dsimp only [V]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ _ := aligned_transfer_18_11 hF he heF hS hSF hlocal hmult

/-- The same local inputs also bound the *actual* reciprocal weight of the
aligned multiples. The factor `11/18` is from the closed upper endpoint. -/
theorem aligned_inv_mass_18_11 {F S : Finset ℕ} {e M : ℕ} {X c : ℝ}
    (hF : ∀ p ∈ F, p.Prime) (he : 0 < e) (heF : ∀ p ∈ F, ¬ p ∣ e)
    (hS : ∀ s ∈ S, 0 < s) (hSF : ∀ s ∈ S, ∀ p ∈ F, ¬ p ∣ s) (hX : 0 < X)
    (hlocal : ∀ s ∈ S, let T := X / ((e : ℝ) * s)
      c * T * (∏ p ∈ F, (1 - 1 / (p : ℝ))) ≤ ((roughIoc F T ((18 / 11) * T)).card : ℝ))
    (hmult : ∀ m ∈ alignedIoc F e S X ((18 / 11) * X), (S.filter fun s => e * s ∣ m).card ≤ M) :
    (11 / 18 : ℝ) * (c / e) * (∏ p ∈ F, (1 - 1 / (p : ℝ))) * (∑ s ∈ S, 1 / (s : ℝ)) ≤
      (M : ℝ) * ∑ m ∈ alignedIoc F e S X ((18 / 11) * X), 1 / (m : ℝ) := by
  let Y := (18 / 11 : ℝ) * X
  let A := alignedIoc F e S X Y
  let V := ∏ p ∈ F, (1 - 1 / (p : ℝ))
  let H := ∑ s ∈ S, 1 / (s : ℝ)
  have hY : 0 < Y := mul_pos (by norm_num) hX
  have hsum : (A.card : ℝ) / Y ≤ ∑ m ∈ A, 1 / (m : ℝ) := by
    calc
      _ = ∑ _m ∈ A, 1 / Y := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hp, _, hhi, _⟩ := mem_roughIoc.mp (mem_alignedIoc.mp hm).1
        exact one_div_le_one_div_of_le (by exact_mod_cast hp) hhi
  calc
    _ = (c * X / e * V * H) / Y := by
      change (11 / 18 : ℝ) * (c / e) * V * H = _
      dsimp only [Y]
      field_simp [hX.ne']
    _ ≤ ((M : ℝ) * A.card) / Y := div_le_div_of_nonneg_right
      (aligned_mass_18_11 hF he heF hS hSF hlocal hmult) hY.le
    _ = (M : ℝ) * ((A.card : ℝ) / Y) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg M)

/-- There are at most `⌊8B/3⌋` distinct prime divisors of `m` in a set of primes
larger than `Q^(3/8)` when `0 < m ≤ Q^B`. Their *product*, not merely each
individual prime, divides `m`. -/
theorem card_large_prime_divisors_le {S : Finset ℕ} {m : ℕ} {Q B : ℝ}
    (hQ : 1 < Q) (hm : 0 < m) (hmQ : (m : ℝ) ≤ Q ^ B)
    (hprime : ∀ s ∈ S, s.Prime) (hbig : ∀ s ∈ S, Q ^ (3 / 8 : ℝ) < s) :
    (S.filter (· ∣ m)).card ≤ ⌊8 * B / 3⌋₊ := by
  let D := S.filter (· ∣ m)
  have hsub : D ⊆ m.primeFactors := by
    intro s hs
    obtain ⟨hs, hd⟩ := mem_filter.mp hs
    exact (hprime s hs).mem_primeFactors hd hm.ne'
  have hdvd : (∏ s ∈ D, s) ∣ m :=
    (prod_dvd_prod_of_subset D m.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd m)
  have hprod : (∏ s ∈ D, (s : ℝ)) ≤ m := by
    rw [← Nat.cast_prod (R := ℝ) (fun s : ℕ => s) D]
    exact_mod_cast Nat.le_of_dvd hm hdvd
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ.le
  have hpows : Q ^ ((3 / 8 : ℝ) * D.card) ≤ Q ^ B := calc
    Q ^ ((3 / 8 : ℝ) * D.card) = (Q ^ (3 / 8 : ℝ)) ^ D.card := Real.rpow_mul_natCast hQ0 _ _
    _ = ∏ _s ∈ D, Q ^ (3 / 8 : ℝ) := (prod_const _).symm
    _ ≤ ∏ s ∈ D, (s : ℝ) := prod_le_prod (fun _ _ => Real.rpow_nonneg hQ0 _)
      fun s hs => (hbig s (mem_filter.mp hs).1).le
    _ ≤ _ := hprod.trans hmQ
  apply Nat.le_floor
  change (D.card : ℝ) ≤ _
  linarith only [(Real.rpow_le_rpow_left_iff hQ).mp hpows]

/-- The large-prime divisor bound controls the actual alignment fibres, even
when some marks divide `e`. -/
theorem alignedMultiplicity_le_floor {S : Finset ℕ} {e m : ℕ} {Q B : ℝ}
    (hQ : 1 < Q) (hm : 0 < m) (hmQ : (m : ℝ) ≤ Q ^ B)
    (hprime : ∀ s ∈ S, s.Prime) (hbig : ∀ s ∈ S, Q ^ (3 / 8 : ℝ) < s) :
    (S.filter fun s => e * s ∣ m).card ≤ ⌊8 * B / 3⌋₊ := by
  have hsub : (S.filter fun s => e * s ∣ m) ⊆ S.filter (· ∣ m) := by
    intro s hs
    obtain ⟨hs, hd⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs, (dvd_mul_left s e).trans hd⟩
  exact (card_le_card hsub).trans (card_large_prime_divisors_le hQ hm hmQ hprime hbig)

/-- In the common range `B ≤ J0 + 2`, a positive natural `J0` gives the
explicit `O(J0)` loss `8 * J0`. Without relating `B` to `J0` the previous
bound is in terms of `B`, not `J0`. -/
theorem alignedMultiplicity_le_J0 {S : Finset ℕ} {e m J0 : ℕ} {Q B : ℝ}
    (hQ : 1 < Q) (hm : 0 < m) (hmQ : (m : ℝ) ≤ Q ^ B)
    (hprime : ∀ s ∈ S, s.Prime) (hbig : ∀ s ∈ S, Q ^ (3 / 8 : ℝ) < s)
    (hJ : 0 < J0) (hBJ : B ≤ (J0 : ℝ) + 2) :
    (S.filter fun s => e * s ∣ m).card ≤ 8 * J0 := by
  apply (alignedMultiplicity_le_floor hQ hm hmQ hprime hbig).trans
  apply Nat.floor_le_of_le
  push_cast
  have hJ' : (1 : ℝ) ≤ J0 := by exact_mod_cast Nat.succ_le_of_lt hJ
  linarith only [hJ', hBJ]

/-- With no prime mark, the neutral mark `1` just selects the `e`-multiples. -/
@[simp] theorem alignedIoc_singleton_one {F : Finset ℕ} {e : ℕ} {X Y : ℝ} :
    alignedIoc F e {1} X Y = (roughIoc F X Y).filter (e ∣ ·) := by
  ext m
  simp [alignedIoc]

/-- The neutral mark has multiplicity at most one, without a size hypothesis. -/
theorem alignedMultiplicity_singleton_one (e m : ℕ) :
    (({1} : Finset ℕ).filter fun s => e * s ∣ m).card ≤ 1 := by
  simpa only [card_singleton] using (card_filter_le ({1} : Finset ℕ) (fun s => e * s ∣ m))

/-- The unmarked specialization is lossless, in fact an equality of counts. -/
theorem aligned_singleton_one_card {F : Finset ℕ} {e : ℕ} {X Y : ℝ}
    (hF : ∀ p ∈ F, p.Prime) (he : 0 < e) (heF : ∀ p ∈ F, ¬ p ∣ e) :
    (alignedIoc F e {1} X Y).card = (roughIoc F (X / e) (Y / e)).card := by
  simpa [alignedIoc, filter_filter] using
    (roughIoc_card_eq_card_fibre (X := X) (Y := Y) hF he heF (mem_singleton_self 1)
      (by decide) (fun p hp => (hF p hp).not_dvd_one)).symm

/-- A ready-to-use transfer with no fibre-bound premise. Use either the neutral
singleton or primes above `Q^(3/8)`. In the latter case the `max 1` is only for
a common bound for the two branches; `alignedMultiplicity_le_floor` gives
the prime-only bound directly. -/
theorem aligned_mass_18_11_prime_or_one {F S : Finset ℕ} {e : ℕ} {X c Q B : ℝ}
    (hF : ∀ p ∈ F, p.Prime) (he : 0 < e) (heF : ∀ p ∈ F, ¬ p ∣ e)
    (hQ : 1 < Q) (hY : (18 / 11) * X ≤ Q ^ B)
    (hmarks : S = {1} ∨ ∀ s ∈ S, s.Prime ∧ Q ^ (3 / 8 : ℝ) < s)
    (hSF : ∀ s ∈ S, ∀ p ∈ F, ¬ p ∣ s)
    (hlocal : ∀ s ∈ S, let T := X / ((e : ℝ) * s)
      c * T * (∏ p ∈ F, (1 - 1 / (p : ℝ))) ≤ ((roughIoc F T ((18 / 11) * T)).card : ℝ)) :
    c * X / e * (∏ p ∈ F, (1 - 1 / (p : ℝ))) * (∑ s ∈ S, 1 / (s : ℝ)) ≤
      ((max 1 ⌊8 * B / 3⌋₊ : ℕ) : ℝ) * (alignedIoc F e S X ((18 / 11) * X)).card := by
  rcases hmarks with rfl | hmarks
  · apply aligned_mass_18_11 hF he heF (by simp) hSF hlocal
    exact fun m _ => (alignedMultiplicity_singleton_one e m).trans (le_max_left _ _)
  · apply aligned_mass_18_11 hF he heF (fun s hs => (hmarks s hs).1.pos) hSF hlocal
    intro m hm
    obtain ⟨hp, _, hy, _⟩ := mem_roughIoc.mp (mem_alignedIoc.mp hm).1
    exact (alignedMultiplicity_le_floor hQ hp (hy.trans hY) (fun s hs => (hmarks s hs).1)
      (fun s hs => (hmarks s hs).2)).trans (le_max_right _ _)

/- Sanity checks. -/

-- Real endpoints are open on the left, closed on the right; zero is never counted.
example : 18 ∈ alignedIoc {5} 2 {3} (35 / 2) 18 ∧
    18 ∉ alignedIoc {5} 2 {3} 18 19 ∧ 0 ∉ roughIoc ∅ (-1) 1 := by norm_num

-- Even though 2 divides 6, a second copy when e = s = 2 is not available.
example : 6 ∉ alignedIoc ∅ 2 {2} 0 8 := by norm_num

-- In (22,36], 24 and 36 carry both marks, 28 and 32 only one, and 5 excludes 30.
-- Thus counting local cofactors gives 6 incidences, not 6 distinct multiples.
example : (∑ s ∈ ({2, 3} : Finset ℕ),
    (roughIoc {5} (22 / (2 * (s : ℝ))) (36 / (2 * (s : ℝ)))).card) = 6 ∧
    (alignedIoc {5} 2 {2, 3} 22 ((18 / 11) * 22)).card = 4 := by
  norm_num [alignedIoc, roughIoc]
  decide

-- The neutral mark counts both odd multiples of 3 in (0,10], once each.
example : (alignedIoc {2} 3 {1} 0 10).card = 2 := by
  rw [aligned_singleton_one_card (by decide) (by decide) (by decide)]
  norm_num [roughIoc]
  decide

end Erdos970.MarkedSmall
