import Submission.Erdos975PositiveShift975
import Submission.Erdos975MiddlePairingReduction
import Mathlib

/-!
An independent prime-cofactor classification for eventually positive
irreducible polynomial values of degree at least three.  It does not prove
the divisor-sum limit and does not use the admitted theorem in `Spec`.
-/

open Polynomial Finset Filter
open Erdos975PositiveShift975 Erdos975DiagonalGrowthReduction Erdos975QuadraticTransferGrowth
  Erdos975CutoffSmoothing Erdos975MiddlePairingReduction

namespace Erdos975PrimeCofactor975

/-- Literal strict middle: `n < q` and `n * q < m`. -/
def MiddleFree (m n : ℕ) : Prop :=
  ∀ q : ℕ, q ∣ m → n < q → m ≤ n * q

/-- If all prime factors of `m` are at most `n`, the least divisor above `n`
comes from a product of two smaller divisors.  A gap in the divisor set near
`n` and the displayed size condition force that product into the middle. -/
theorem central_divisor_of_small_primes
    (m n k : ℕ) (hn : 1 ≤ n) (hnm : n < m)
    (hsize : n * (n - k)^2 < m)
    (hgap : ∀ q : ℕ, q ∣ m → 0 < q → q ≤ n → q ≤ n - k)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ n) :
    ∃ q : ℕ, q ∣ m ∧ n < q ∧ n * q < m := by
  classical
  have hex : ∃ q : ℕ, q ∣ m ∧ n < q := ⟨m, dvd_rfl, hnm⟩
  let q := Nat.find hex
  have hq : q ∣ m ∧ n < q := Nat.find_spec hex
  have hqpos : 0 < q := by omega
  have hq1 : q ≠ 1 := by omega
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
  have hpm : p ∣ m := dvd_trans hpq hq.1
  have hpN : p ≤ n := hprimes p hp hpm
  let b := q / p
  have hbq : b ∣ q := Nat.div_dvd_of_dvd hpq
  have hbm : b ∣ m := dvd_trans hbq hq.1
  have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd hqpos hpq) hp.pos
  have hblt : b < q := Nat.div_lt_self hqpos hp.one_lt
  have hble : b ≤ n := by
    by_contra h
    have hbgt : n < b := Nat.lt_of_not_ge h
    have hqb : q ≤ b := Nat.find_min' hex ⟨hbm, hbgt⟩
    omega
  have hbsmall : b ≤ n - k := hgap b hbm hbpos hble
  have hpsmall : p ≤ n - k := hgap p hpm hp.pos hpN
  have hmul : b * p ≤ (n - k)^2 := by
    calc
      b * p ≤ (n - k) * (n - k) := Nat.mul_le_mul hbsmall hpsmall
      _ = (n - k)^2 := by ring
  have hqeq : b * p = q := Nat.div_mul_cancel hpq
  have hqbound : q ≤ (n - k)^2 := by simpa only [hqeq] using hmul
  refine ⟨q, hq.1, hq.2, ?_⟩
  exact (Nat.mul_le_mul_left n hqbound).trans_lt hsize

/-- A prime factor exceeding `n` whose cofactor is at most `n` leaves no
strict middle divisor. -/
theorem middle_free_of_prime_cofactor
    (m n p : ℕ) (hm : 0 < m) (hp : p.Prime)
    (hpm : p ∣ m) (ha : m / p ≤ n) : MiddleFree m n := by
  intro q hqm hnq
  have hfac : p * (m / p) = m := Nat.mul_div_cancel' hpm
  by_cases hpq : p ∣ q
  · obtain ⟨b, hqb⟩ := hpq
    obtain ⟨c, hmc⟩ := hqm
    have haeq : m / p = b * c := by
      apply Nat.mul_left_cancel hp.pos
      calc
        p * (m / p) = m := hfac
        _ = q * c := hmc
        _ = p * (b * c) := by rw [hqb]; ring
    have hbpos : 0 < b := by
      have hqpos : 0 < q := by omega
      rw [hqb] at hqpos
      by_contra hb
      have hb0 : b = 0 := by omega
      simp [hb0] at hqpos
    have hc : c ≤ n := (Nat.le_mul_of_pos_left c hbpos).trans (haeq ▸ ha)
    calc
      m = q * c := hmc
      _ ≤ q * n := Nat.mul_le_mul_left q hc
      _ = n * q := by ring
  · have hqa : q ∣ m / p :=
      (hp.coprime_iff_not_dvd.mpr hpq).symm.dvd_of_dvd_mul_left
        (by rw [hfac]; exact hqm)
    have hapos : 0 < m / p := by
      have hp_le : p ≤ m := Nat.le_of_dvd hm hpm
      exact Nat.div_pos hp_le hp.pos
    have hqn : q ≤ n := (Nat.le_of_dvd hapos hqa).trans ha
    omega

/-- The gap/size hypotheses characterize an empty middle by a single large
prime with a cofactor no larger than the input. -/
theorem middle_free_iff_prime_cofactor
    (m n k : ℕ) (hn : 1 ≤ n) (hnm : n < m)
    (hsize : n * (n - k)^2 < m)
    (hgap : ∀ q : ℕ, q ∣ m → 0 < q → q ≤ n → q ≤ n - k) :
    MiddleFree m n ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ n < p ∧ m / p ≤ n := by
  constructor
  · intro hfree
    have hlarge : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ n < p := by
      by_contra hh
      have hprimes : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ n := by
        intro p hp hpm
        by_contra hpn
        exact hh ⟨p, hp, hpm, Nat.lt_of_not_ge hpn⟩
      obtain ⟨q, hqm, hnq, hmiddle⟩ :=
        central_divisor_of_small_primes m n k hn hnm hsize hgap hprimes
      exact (not_lt_of_ge (hfree q hqm hnq)) hmiddle
    obtain ⟨p, hp, hpm, hpn⟩ := hlarge
    refine ⟨p, hp, hpm, hpn, ?_⟩
    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hfree p hpm hpn)
  · rintro ⟨p, hp, hpm, hpn, ha⟩
    exact middle_free_of_prime_cofactor m n p (by omega) hp hpm ha


/-- In the classified case, the large prime is strictly greater than every
other prime divisor.  Its square cannot divide `m`. -/
theorem prime_cofactor_is_strictly_largest
    (m n p : ℕ) (hm : 0 < m) (hp : p.Prime) (hpn : n < p)
    (hpm : p ∣ m) (ha : m / p ≤ n) :
    (∀ r : ℕ, r.Prime → r ∣ m → r ≠ p → r < p) ∧ ¬ p * p ∣ m := by
  have hfac : p * (m / p) = m := Nat.mul_div_cancel' hpm
  have hapos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
  have hnot : ¬p ∣ m / p := Nat.not_dvd_of_pos_of_lt hapos (lt_of_le_of_lt ha hpn)
  constructor
  · intro r hr hrm hne
    have hrprod : r ∣ p * (m / p) := by rw [hfac]; exact hrm
    rcases hr.dvd_mul.mp hrprod with hrp | hra
    · rcases (Nat.dvd_prime hp).mp hrp with hr1 | hrp'
      · exact (hr.ne_one hr1).elim
      · exact (hne hrp').elim
    · exact lt_of_le_of_lt ((Nat.le_of_dvd hapos hra).trans ha) hpn
  · intro hp2
    exact hnot ((Nat.dvd_div_iff_mul_dvd hpm).mpr hp2)

/-- An irreducible integer polynomial of degree at least two has no integer
root. -/
theorem no_integer_root_of_irreducible
    (f : ℤ[X]) (hirr : Irreducible f) (hdeg : 2 ≤ f.natDegree) (a : ℤ) :
    f.eval a ≠ 0 := by
  intro hroot
  have hlinear : (Polynomial.X - Polynomial.C a : ℤ[X]) ∣ f :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  have hreverse : f ∣ (Polynomial.X - Polynomial.C a : ℤ[X]) :=
    (Polynomial.irreducible_X_sub_C a).dvd_symm hirr hlinear
  have hle := Polynomial.natDegree_le_of_dvd hreverse
    (Polynomial.monic_X_sub_C a).ne_zero
  rw [Polynomial.natDegree_X_sub_C] at hle
  omega

/-- A concrete finite bound excludes every divisor in a fixed-width interval
below the input.  This is the actual polynomial congruence `f(n) ≡ f(h)
mod (n-h)`; nonzero evaluations at the finitely many `h` are essential. -/
theorem polynomial_divisor_gap
    (f : ℤ[X]) (k n : ℕ)
    (hnoroot : ∀ h : ℕ, h ≤ k → f.eval (h : ℤ) ≠ 0)
    (hN : k + (∑ h ∈ Finset.range (k + 1), (f.eval (h : ℤ)).natAbs) + 1 ≤ n) :
    ∀ q : ℕ, q ∣ (f.eval (n : ℤ)).natAbs → 0 < q → q ≤ n → q ≤ n - k := by
  intro q hq hqpos hqn
  by_contra hbad
  let h := n - q
  have hhk : h ≤ k := by dsimp [h]; omega
  have hcast : (n : ℤ) - (h : ℤ) = (q : ℤ) := by
    dsimp [h]
    rw [Int.natCast_sub hqn]
    ring
  have hdiff : (q : ℤ) ∣ f.eval (n : ℤ) - f.eval (h : ℤ) := by
    rw [← hcast]
    exact Polynomial.sub_dvd_eval_sub (n : ℤ) (h : ℤ) f
  have hqeval : (q : ℤ) ∣ f.eval (n : ℤ) := Int.natCast_dvd.mpr hq
  have hqevalh : (q : ℤ) ∣ f.eval (h : ℤ) := by
    have hh := dvd_sub hqeval hdiff
    simpa only [sub_sub_cancel] using hh
  have hqabs : q ∣ (f.eval (h : ℤ)).natAbs := Int.natCast_dvd.mp hqevalh
  have habspos : 0 < (f.eval (h : ℤ)).natAbs := Int.natAbs_pos.mpr (hnoroot h hhk)
  have hle : q ≤ (f.eval (h : ℤ)).natAbs := Nat.le_of_dvd habspos hqabs
  have hsum : (f.eval (h : ℤ)).natAbs ≤
      ∑ h ∈ Finset.range (k + 1), (f.eval (h : ℤ)).natAbs := by
    exact Finset.single_le_sum
      (f := fun i : ℕ => (f.eval (i : ℤ)).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  omega

#print axioms prime_cofactor_is_strictly_largest
#print axioms no_integer_root_of_irreducible
#print axioms polynomial_divisor_gap
#print axioms central_divisor_of_small_primes
#print axioms middle_free_of_prime_cofactor
#print axioms middle_free_iff_prime_cofactor


/-- A nonnegative-coefficient polynomial of degree at least three, with
positive leading coefficient, dominates the input cube. -/
theorem eval_cube_le_of_coeff_nonneg
    (g : ℤ[X]) (hcoeff : ∀ i : ℕ, 0 ≤ g.coeff i)
    (hdeg : 3 ≤ g.natDegree) (hpositive : 0 < g.coeff g.natDegree)
    (n : ℕ) (hn : 1 ≤ n) : (n : ℤ)^3 ≤ g.eval (n : ℤ) := by
  have hpow : (n : ℤ)^3 ≤ (n : ℤ)^g.natDegree := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < n) hdeg)
  have hpow0 : 0 ≤ (n : ℤ)^g.natDegree := pow_nonneg (by positivity) _
  have hcoef1 : (1 : ℤ) ≤ g.coeff g.natDegree := by omega
  have hterm : g.coeff g.natDegree * (n : ℤ)^g.natDegree ≤ g.eval (n : ℤ) := by
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.single_le_sum
      (f := fun i : ℕ => g.coeff i * (n : ℤ)^i)
    · intro i hi
      exact mul_nonneg (hcoeff i) (pow_nonneg (by positivity) _)
    · exact Finset.mem_range.mpr (by omega)
  calc
    (n : ℤ)^3 ≤ (n : ℤ)^g.natDegree := hpow
    _ ≤ g.coeff g.natDegree * (n : ℤ)^g.natDegree := by nlinarith
    _ ≤ g.eval (n : ℤ) := hterm

/-- An elementary comparison for a fixed translation and a slightly wider
fixed gap. -/
theorem shifted_cube_dominates (T n : ℕ) (hn : 2*T + 2 ≤ n) :
    n * (n - (2*T + 2))^2 < (n - T)^3 := by
  have hna : n - T + T = n := Nat.sub_add_cancel (by omega)
  have hnb : n - (2*T+2) + T + 2 = n - T := by omega
  have hsq : n * (n - (2*T+2)) < (n - T)^2 := by
    let a := n - (2*T+2)
    have ha : a + (2*T+2) = n := Nat.sub_add_cancel hn
    have hb : a + T + 2 = n - T := by dsimp [a]; omega
    change n * a < (n - T)^2
    calc
      n * a = (a + (2*T+2)) * a := by rw [ha]
      _ < (a + T + 2)^2 := by nlinarith
      _ = (n - T)^2 := by rw [hb]
  have hsub : n - (2*T+2) ≤ n - T := by omega
  have hpos : 0 < n - T := by omega
  calc
    n * (n - (2*T+2))^2 = (n * (n - (2*T+2))) * (n - (2*T+2)) := by ring
    _ ≤ (n * (n - (2*T+2))) * (n - T) := Nat.mul_le_mul_left _ hsub
    _ < (n - T)^2 * (n - T) := Nat.mul_lt_mul_of_pos_right hsq hpos
    _ = (n - T)^3 := by ring

/-- Every eventually positive integral polynomial of degree at least three
has a fixed gap width for which its values dominate `n*(n-k)^2`. -/
theorem exists_fixed_gap_growth
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, n * (n - k)^2 < value f n := by
  obtain ⟨T, hcoeff, hcoeffpos, _⟩ :=
    exists_nonnegative_coefficient_shift f (by omega) hpos
  let g : ℤ[X] := Polynomial.taylor (T : ℤ) f
  have hgdeg : 3 ≤ g.natDegree := by
    simpa only [g, Polynomial.natDegree_taylor] using hdeg
  have hglead : 0 < g.coeff g.natDegree := by
    change 0 < ((Polynomial.taylor (T : ℤ)) f).coeff
      ((Polynomial.taylor (T : ℤ)) f).natDegree
    rw [Polynomial.natDegree_taylor]
    exact hcoeffpos _ le_rfl
  refine ⟨2*T+2, ?_⟩
  filter_upwards [eventually_ge_atTop (2*T+2), hpos.natCast_atTop] with n hn hnpos
  have hnt : T ≤ n := by omega
  have hnpos' : 1 ≤ n - T := by omega
  have hge := eval_cube_le_of_coeff_nonneg g hcoeff hgdeg hglead (n - T) hnpos'
  have hcast : (((n - T : ℕ) : ℤ) + (T : ℤ)) = (n : ℤ) := by
    exact_mod_cast (Nat.sub_add_cancel hnt)
  have heval : ((n - T : ℕ) : ℤ)^3 ≤ f.eval (n : ℤ) := by
    simpa only [g, Polynomial.taylor_eval, hcast] using hge
  have hvalue : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have hnat : (n - T)^3 ≤ value f n := by
    exact_mod_cast (hvalue ▸ heval)
  exact (shifted_cube_dominates T n hn).trans_le hnat

/-- For every polynomial in the higher-degree case of the specification,
the middle band is eventually empty exactly when the value has one prime
factor larger than the input and a cofactor no larger than the input.
The large prime is in fact the largest prime factor and occurs once. -/
theorem eventual_middle_free_iff_prime_cofactor
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop,
      MiddleFree (value f n) n ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ value f n ∧ n < p ∧ value f n / p ≤ n := by
  obtain ⟨k, hsize⟩ := exists_fixed_gap_growth f hdeg hpos
  have hnoroot : ∀ h : ℕ, h ≤ k → f.eval (h : ℤ) ≠ 0 := by
    intro h _
    exact no_integer_root_of_irreducible f hirr (by omega) (h : ℤ)
  let B := ∑ h ∈ Finset.range (k+1), (f.eval (h : ℤ)).natAbs
  filter_upwards [hsize, hpos.natCast_atTop,
    eventually_square_lt_value f hdeg hpos,
    eventually_ge_atTop (k+B+1), eventually_ge_atTop (2 : ℕ)] with n hnsize hnpos hnsquare hnB hn2
  have hnvalue : n < value f n := by nlinarith
  have habs : (f.eval (n : ℤ)).natAbs = value f n := by
    apply Int.ofNat_inj.mp
    dsimp only [value]
    rw [Int.natAbs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  have hgap : ∀ q : ℕ, q ∣ value f n → 0 < q → q ≤ n → q ≤ n-k := by
    intro q hq hqpos hqn
    apply polynomial_divisor_gap f k n hnoroot (by simpa [B] using hnB) q
    · simpa [habs] using hq
    · exact hqpos
    · exact hqn
  exact middle_free_iff_prime_cofactor (value f n) n k (by omega) hnvalue hnsize hgap

#print axioms eval_cube_le_of_coeff_nonneg
#print axioms shifted_cube_dominates
#print axioms exists_fixed_gap_growth
#print axioms eventual_middle_free_iff_prime_cofactor


/-- The elementary `MiddleFree` predicate is exactly the vanishing of the
existing divisor-pair middle count, for a positive integer. -/
theorem middle_free_iff_middle_eq_zero (m n : ℕ) (hm : 0 < m) :
    MiddleFree m n ↔ middle m n = 0 := by
  classical
  have hprod (q : ℕ) (hq : q ∈ m.divisors) :
      n < m / q ↔ n * q < m := by
    have hqpos : 0 < q := Nat.pos_of_mem_divisors hq
    have hqdvd : q ∣ m := (Nat.mem_divisors.mp hq).1
    have hfac : (m / q) * q = m := Nat.div_mul_cancel hqdvd
    constructor
    · intro h
      have := Nat.mul_lt_mul_of_pos_right h hqpos
      omega
    · intro h
      by_contra hh
      have hle : m / q ≤ n := by omega
      have := Nat.mul_le_mul_right q hle
      omega
  constructor
  · intro hfree
    unfold middle
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro q hq hcond
    have hqdiv : q ∣ m := (Nat.mem_divisors.mp hq).1
    have hlt : n * q < m := (hprod q hq).mp hcond.2
    exact (not_lt_of_ge (hfree q hqdiv hcond.1)) hlt
  · intro hzero q hq hnq
    by_contra hh
    have hlt : n * q < m := by omega
    have hqmem : q ∈ m.divisors := Nat.mem_divisors.mpr ⟨hq, by omega⟩
    have hqmiddle : n < m / q := (hprod q hqmem).mpr hlt
    have hmem : q ∈ m.divisors.filter (fun d => n < d ∧ n < m / d) :=
      Finset.mem_filter.mpr ⟨hqmem, hnq, hqmiddle⟩
    have hempty : m.divisors.filter (fun d => n < d ∧ n < m / d) = ∅ :=
      Finset.card_eq_zero.mp hzero
    rw [hempty] at hmem
    simp at hmem

/-- Pointwise polynomial classification expressed using the existing
`diagonalMiddle` count.  This theorem proves no summatory asymptotic. -/
theorem eventual_diagonalMiddle_eq_zero_iff_prime_cofactor
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop,
      diagonalMiddle f n = 0 ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ value f n ∧ n < p ∧ value f n / p ≤ n := by
  filter_upwards [eventual_middle_free_iff_prime_cofactor f hdeg hirr hpos,
    eventually_square_lt_value f hdeg hpos] with n hclass hlarge
  have hm : 0 < value f n := by omega
  change middle (value f n) n = 0 ↔ _
  exact (middle_free_iff_middle_eq_zero (value f n) n hm).symm.trans hclass

/-- The same classification for the exact real-quotient band appearing in
the existing existence-only reduction. -/
theorem eventual_realMiddleBand_eq_zero_iff_prime_cofactor
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop,
      realMiddleBand f n = 0 ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ value f n ∧ n < p ∧ value f n / p ≤ n := by
  filter_upwards [eventual_diagonalMiddle_eq_zero_iff_prime_cofactor f hdeg hirr hpos,
    eventually_ge_atTop (1 : ℕ)] with n hclass hn
  rw [← diagonalMiddle_eq_realMiddleBand f n (by omega)]
  exact hclass

#print axioms middle_free_iff_middle_eq_zero
#print axioms eventual_diagonalMiddle_eq_zero_iff_prime_cofactor
#print axioms eventual_realMiddleBand_eq_zero_iff_prime_cofactor


/-- The divisor weight on an empty-middle input is twice the weight of its
small cofactor.  The coprimality is forced by `n < p` and `m/p ≤ n`. -/
theorem prime_cofactor_divisor_count
    (m n p : ℕ) (hm : 0 < m) (hp : p.Prime) (hpn : n < p)
    (hpm : p ∣ m) (ha : m / p ≤ n) :
    m.divisors.card = 2 * (m / p).divisors.card := by
  have hfac : p * (m / p) = m := Nat.mul_div_cancel' hpm
  have hapos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
  have hnot : ¬p ∣ m / p := Nat.not_dvd_of_pos_of_lt hapos (lt_of_le_of_lt ha hpn)
  have hcop : p.Coprime (m / p) := hp.coprime_iff_not_dvd.mpr hnot
  have hpcount : p.divisors.card = 2 := by
    rw [hp.divisors]
    exact Finset.card_pair (Ne.symm hp.ne_one)
  calc
    m.divisors.card = (p * (m / p)).divisors.card := by rw [hfac]
    _ = p.divisors.card * (m / p).divisors.card := hcop.card_divisors_mul
    _ = 2 * (m / p).divisors.card := by rw [hpcount]

/-- The `Spec` middle is eventually empty exactly in the prime-cofactor
case, including the explicit divisor weight and the uniqueness of the
largest prime. -/
theorem eventual_realMiddleBand_eq_zero_iff_weighted_prime_cofactor
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop,
      realMiddleBand f n = 0 ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ value f n ∧ n < p ∧ value f n / p ≤ n ∧
          (∀ r : ℕ, r.Prime → r ∣ value f n → r ≠ p → r < p) ∧
          ¬ p * p ∣ value f n ∧
          (value f n).divisors.card = 2 * (value f n / p).divisors.card := by
  filter_upwards [eventual_realMiddleBand_eq_zero_iff_prime_cofactor f hdeg hirr hpos,
    eventually_square_lt_value f hdeg hpos] with n hclass hlarge
  have hm : 0 < value f n := by omega
  constructor
  · intro hzero
    obtain ⟨p, hp, hpm, hpn, ha⟩ := hclass.mp hzero
    have hgreat := prime_cofactor_is_strictly_largest (value f n) n p hm hp hpn hpm ha
    refine ⟨p, hp, hpm, hpn, ha, hgreat.1, hgreat.2, ?_⟩
    exact prime_cofactor_divisor_count (value f n) n p hm hp hpn hpm ha
  · rintro ⟨p, hp, hpm, hpn, ha, _, _, _⟩
    exact hclass.mpr ⟨p, hp, hpm, hpn, ha⟩

#print axioms prime_cofactor_divisor_count
#print axioms eventual_realMiddleBand_eq_zero_iff_weighted_prime_cofactor

/-- For an irreducible polynomial of degree at least two, an input cannot
itself divide the positive value once the input is sufficiently large. -/
theorem eventual_input_not_dvd_value
    (f : ℤ[X]) (hdeg : 2 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop, ¬ n ∣ value f n := by
  have hnoroot : ∀ h : ℕ, h ≤ 1 → f.eval (h : ℤ) ≠ 0 := by
    intro h _
    exact no_integer_root_of_irreducible f hirr hdeg (h : ℤ)
  let B := ∑ h ∈ Finset.range (1 + 1), (f.eval (h : ℤ)).natAbs
  filter_upwards [hpos.natCast_atTop, eventually_ge_atTop (1+B+1),
    eventually_ge_atTop (1 : ℕ)] with n hnpos hnB hn
  have habs : (f.eval (n : ℤ)).natAbs = value f n := by
    apply Int.ofNat_inj.mp
    dsimp only [value]
    rw [Int.natAbs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  intro hdiv
  have hgap := polynomial_divisor_gap f 1 n hnoroot (by simpa [B] using hnB) n
    (by simpa [habs] using hdiv) (by omega) (le_refl n)
  omega

/-- For large inputs, the exact strict middle is empty precisely when a
prime divisor exceeds `f(n)/n`, expressed without real division.  This is
an all-degree polynomial classification, not a summatory asymptotic. -/
theorem eventual_realMiddleBand_eq_zero_iff_giant_prime
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop,
      realMiddleBand f n = 0 ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ value f n ∧ value f n < n * p := by
  filter_upwards [eventual_realMiddleBand_eq_zero_iff_prime_cofactor f hdeg hirr hpos,
    eventual_input_not_dvd_value f (by omega) hirr hpos,
    eventually_square_lt_value f hdeg hpos, eventually_ge_atTop (1 : ℕ)]
    with n hclass hnot hlarge hn
  constructor
  · intro hzero
    obtain ⟨p, hp, hpm, hpn, ha⟩ := hclass.mp hzero
    have hadiv : value f n / p ∣ value f n := Nat.div_dvd_of_dvd hpm
    have hane : value f n / p ≠ n := by
      intro heq
      apply hnot
      simpa only [heq] using hadiv
    have halt : value f n / p < n := by omega
    have hfac : p * (value f n / p) = value f n := Nat.mul_div_cancel' hpm
    refine ⟨p, hp, hpm, ?_⟩
    have hmul := Nat.mul_lt_mul_of_pos_left halt hp.pos
    simpa only [hfac, Nat.mul_comm] using hmul
  · rintro ⟨p, hp, hpm, hgiant⟩
    have hpn : n < p := by
      by_contra h
      have hp_le : p ≤ n := by omega
      have hmul := Nat.mul_le_mul_left n hp_le
      have hsq : n * n < value f n := by simpa only [pow_two] using hlarge
      omega
    have hfac : p * (value f n / p) = value f n := Nat.mul_div_cancel' hpm
    have halt : value f n / p < n := by
      by_contra h
      have hle : n ≤ value f n / p := by omega
      have hmul := Nat.mul_le_mul_left p hle
      rw [hfac] at hmul
      have hmul' : n * p ≤ value f n := by simpa only [Nat.mul_comm] using hmul
      exact (not_lt_of_ge hmul') hgiant
    exact hclass.mpr ⟨p, hp, hpm, hpn, Nat.le_of_lt halt⟩

#print axioms eventual_input_not_dvd_value
#print axioms eventual_realMiddleBand_eq_zero_iff_giant_prime

end Erdos975PrimeCofactor975
