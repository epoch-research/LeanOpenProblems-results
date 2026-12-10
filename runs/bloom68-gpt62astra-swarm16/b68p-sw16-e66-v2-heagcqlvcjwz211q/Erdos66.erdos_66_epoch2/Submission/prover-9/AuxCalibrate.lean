import FormalConjecturesUtil

/-! # Choosing a second splitting prime and calibrating radix/entropy losses

Only bounded *logarithmic* gaps in one fixed class `1 mod Q` are needed. The
lemma `Erdos66.Primes.eventually_exists_prime_log_interval` from `PrimeGap`
gives the assumption `Gap Q` directly, with `(a := 1)`.
-/

namespace Erdos66.AuxCalibrate
open Finset Filter
open scoped Topology

/-- Common modulus guaranteeing the simultaneous splitting of a list of positive radicals. -/
def splitMod {ι : Type*} [Fintype ι] (d : ι → ℕ) : ℕ := 4 * ∏ i, d i

lemma splitMod_pos {ι : Type*} [Fintype ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) : 0 < splitMod d :=
  Nat.mul_pos (by decide) (prod_pos (fun i _ ↦ hd i))

lemma splitMod_squares {ι : Type*} [Fintype ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {q : ℕ} (hp : q.Prime) (hmod : (q : ZMod (splitMod d)) = 1) :
    ∀ i, IsSquare (d i : ZMod q) := by
  classical
  have : Fact q.Prime := ⟨hp⟩
  have hmod' : q ≡ 1 [MOD splitMod d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa)
  have hodd : Odd q := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one
    (show q ≡ 1 [MOD 4] from hmod'.of_dvd (dvd_mul_right _ _)))
  intro i
  have hh := hmod'.of_dvd (show 4 * d i ∣ splitMod d from Nat.mul_dvd_mul_left _
    (dvd_prod_of_mem _ (mem_univ i)))
  have hq : q % (4*d i) = 1 := by
    change q % (4*d i) = 1 % (4*d i) at hh
    rwa [Nat.mod_eq_of_lt (by have := hd i; omega : 1 < 4*d i)] at hh
  by_contra hn
  have hleg := (legendreSym.eq_neg_one_iff' _).mpr hn
  rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.mod_right' _ hodd,hq,jacobiSym.one_right] at hleg
  contradiction

/-- The logarithmic Dirichlet theorem as needed here. -/
abbrev Gap (M : ℕ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∃ q : ℕ, q.Prime ∧ (q : ZMod M) = 1 ∧
    Real.log (10/9 : ℝ) * t < Real.log q ∧ Real.log q < Real.log 10 * t

/-- Universal (not modulus-dependent) loss converting logarithmic windows to power windows. -/
noncomputable def gapLoss : ℝ := 2 * Real.log 10 / Real.log (10/9 : ℝ)

lemma gapLoss_pos : 0 < gapLoss := by
  dsimp [gapLoss]
  exact div_pos (mul_pos two_pos (Real.log_pos (by norm_num))) (Real.log_pos (by norm_num))

/-- The auxiliary prime can be chosen larger than any fixed multiple of `B^r`, while
its logarithm costs at most `gapLoss * r * log B`. -/
lemma prime_above_power {M : ℕ} (g : Gap M) (r : ℕ) (hr : 0 < r) (C : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ (q : ZMod M) = 1 ∧ C * B^r < q ∧
      Real.log q ≤ gapLoss * r * Real.log B := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hl : 0 < Real.log (10/9 : ℝ) := Real.log_pos (by norm_num)
  let A : ℝ := 2 * r / Real.log (10/9 : ℝ)
  have hA : 0 < A := div_pos (mul_pos two_pos hr') hl
  have ht : Tendsto (fun B : ℕ ↦ A * Real.log B) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hA
  filter_upwards [ht.eventually g, eventually_ge_atTop (C+2)] with B hwin hB
  obtain ⟨q, hpr, hq, h1, h2⟩ := hwin
  dsimp only [A] at h1 h2
  have hbP : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB' : C ≤ B^r := (by omega : C ≤ B).trans (Nat.le_pow hr)
  have : (B^r)^2 < q := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (Real.log_lt_log_iff (by exact_mod_cast (show 0 < (B^r)^2 from Nat.pow_pos (Nat.pow_pos (by omega)))) (by exact_mod_cast hpr.pos)).mp
    push_cast
    rw [Real.log_pow, Real.log_pow]
    calc
      _ = Real.log (10/9 : ℝ) * (2 * r / Real.log (10/9 : ℝ) * Real.log B) := by field_simp; ring
      _ < _ := h1
  refine ⟨q,hpr,hq,?_,?_⟩
  · rw [sq] at this
    exact (Nat.mul_le_mul_right _ hB').trans_lt this
  · refine h2.le.trans_eq ?_
    dsimp [gapLoss]; ring

/-- A radix just large enough for `m` digits covering a box of radius `L*R`. -/
def digitBase (m L R : ℕ) : ℕ := Nat.nthRoot m (L*R) + 1

lemma digitBase_bounds (m L R : ℕ) (hm : 0 < m) (hL : 0 < L) (hR : 0 < R) :
    2 ≤ digitBase m L R ∧ L*R < digitBase m L R ^ m ∧ digitBase m L R ^ m ≤ 2^m * L*R := by
  have hx := Nat.pow_nthRoot_le (n := m) (a := L*R) (Or.inl hm.ne')
  have hb : 1 ≤ Nat.nthRoot m (L*R) := (Nat.le_nthRoot_iff hm.ne').mpr (by rw [one_pow]; exact Nat.mul_pos hL hR)
  refine ⟨by unfold digitBase; omega,Nat.lt_pow_nthRoot_add_one hm.ne' _,?_⟩
  calc
    digitBase m L R ^ m ≤ (2 * Nat.nthRoot m (L*R))^m := Nat.pow_le_pow_left (by unfold digitBase; omega) _
    _ ≤ _ := by rw [mul_pow, mul_assoc]; exact Nat.mul_le_mul_left _ hx

lemma tendsto_digitBase (m L : ℕ) (hm : 0 < m) (hL : 0 < L) : Tendsto (digitBase m L) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b^m)] with R hR
  unfold digitBase
  have := (Nat.le_nthRoot_iff hm.ne').mpr (hR.trans (Nat.le_mul_of_pos_left _ hL))
  omega

/-- Whole calibration for a finite collection of fixed parameters. Here `A` covers the
fixed portion of the color palette (e.g. parity and coarse bin in every digit), `C`
can absorb all multiplication/height constants and `L*R` is the coordinate box to
represent. The coefficient in the final entropy bound is independent of *all* of
those parameters, including the field degree `r`.

When the large target prime `p` satisfies `R^r ≤ p`, replace the last logarithm by
`log p` using monotonicity. -/
theorem calibrate {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (g : Gap (splitMod d)) (r m L A C N : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hL : 0 < L) (hA : 0 < A) :
    ∀ᶠ R : ℕ in atTop, ∃ B q : ℕ, q.Prime ∧ N < q ∧ (∀ i, IsSquare (d i : ZMod q)) ∧
      2 ≤ B ∧ L * R < B^m ∧ B^m ≤ 2^m * L * R ∧ C * B^r < q ∧
      Real.log ((A*q : ℕ) : ℝ) ≤ ((2*gapLoss+1)/m) * Real.log ((R^r : ℕ) : ℝ) := by
  have htop := tendsto_digitBase m L hm hL
  filter_upwards [htop.eventually (prime_above_power g r hr (C+N+1)),
    eventually_ge_atTop (2^m * L + A^m + 1)] with R hw hR
  obtain ⟨q,hpr,hmod,hLow,hlog⟩ := hw
  let B := digitBase m L R
  have hpR : 0 < R := by omega
  obtain ⟨h2,hlo,hhi⟩ := digitBase_bounds m L R hm hL hpR
  change 2 ≤ B at h2
  change (C+N+1) * B^r < q at hLow
  have hBn : 0 < B := by omega
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hqN : N < q := calc
    N ≤ (C+N+1)*B^r := le_trans (by omega : N ≤ C+N+1) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hBn))
    _ < _ := hLow
  have hqC : C * B^r < q := (Nat.mul_le_mul_right _ (by omega : C ≤ C+N+1)).trans_lt hLow
  refine ⟨B,q,hpr,hqN,splitMod_squares hd hpr hmod,h2,hlo,hhi,hqC,?_⟩
  have hlB : (m:ℝ) * Real.log B ≤ 2 * Real.log R := by
    have heq : B^m ≤ R^2 := calc
      _ ≤ 2^m*L*R := hhi
      _ ≤ R*R := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    have h' := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hBn : 0 < (B:ℝ)) m)
      (show (B:ℝ)^m ≤ (R:ℝ)^2 by exact_mod_cast heq)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h'
  have hlA : (m:ℝ) * Real.log A ≤ r * Real.log R := by
    have heq : A^m ≤ R^r := (by omega : A^m ≤ R).trans (Nat.le_pow hr)
    have h' := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hA : 0 < (A:ℝ)) m)
      (show (A:ℝ)^m ≤ (R:ℝ)^r by exact_mod_cast heq)
    simpa only [Real.log_pow] using h'
  change Real.log q ≤ gapLoss * r * Real.log B at hlog
  push_cast
  rw [Real.log_mul (by positivity) (by exact_mod_cast hpr.ne_zero), Real.log_pow]
  apply (le_of_mul_le_mul_left (a := (m:ℝ)) _ hm')
  calc
    _ ≤ r*Real.log R + (gapLoss*r) * (2*Real.log R) := by
      rw [mul_add]
      apply add_le_add hlA
      calc
        _ ≤ (m:ℝ)*(gapLoss*r*Real.log B) := mul_le_mul_of_nonneg_left hlog hm'.le
        _ = (gapLoss*r)*(m*Real.log B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlB (mul_nonneg gapLoss_pos.le hr'.le)
    _ = _ := by field_simp; ring

end Erdos66.AuxCalibrate
