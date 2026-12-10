import Submission.E773.CombLift
import Submission.E773.Base

/-! # Positive ternary rows and genuine common Fourier peaks

All averages below are finite. `weighted_peak` is the signed, weighted form of the
three-factor Hölder/max argument: a large *real part of the sum*, not a large sum
of absolute values, forces one positive real part. `macro_peak` performs the
chart normalization before applying the estimate. -/

noncomputable section
namespace E773.TrianglePeaks15
open Finset

variable {ι : Type*}

/-- Cubic AM-GM, in a form which does not require dividing by the entries. -/
private lemma amgm_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ ((x+y+z)/3)^3 := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3)
    (w₃ := 1/3) (by norm_num) (by norm_num) (by norm_num) hx hy hz (by norm_num)
  have h' := pow_le_pow_left₀ (by positivity) h 3
  simp only [mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy,
    ← Real.rpow_mul_natCast hz] at h'
  norm_num at h'
  calc _ ≤ _ := h'
       _ = _ := by ring

/-- A ratio pigeonhole which also ensures a *strictly positive* contributing
value. No sign assumption on `f`. -/
private lemma positive_share (T : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hg : ∀ i ∈ T, 0 ≤ g i)
    (hpos : 0 < ∑ i ∈ T, w i * f i) (h : (∑ i ∈ T, w i*g i) ≤ ∑ i ∈ T, w i*f i) :
    ∃ i ∈ T, 0 < f i ∧ g i ≤ f i := by
  by_contra hn
  have he (i) (hi : i ∈ T) (hf : 0 < f i) : f i < g i :=
    lt_of_not_ge fun h' => hn ⟨i, hi, hf, h'⟩
  have hex : ∃ i ∈ T, 0 < w i * f i := by
    by_contra! hno
    exact (not_lt_of_ge (sum_nonpos hno)) hpos
  obtain ⟨i, hi, hp⟩ := hex
  have hpair := (mul_pos_iff.mp hp).resolve_right fun p => (hw i hi).not_gt p.1
  apply (not_lt_of_ge h) (sum_lt_sum ?_ ⟨i, hi, mul_lt_mul_of_pos_left (he i hi hpair.2) hpair.1⟩)
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (hw j hj)
  by_cases hfj : 0 < f j
  · exact (he j hj hfj).le
  · exact (le_of_not_gt hfj).trans (hg j hj)

/-- Weighted signed Hölder/max estimate. The three `B`s bound the *weighted
sums* of squared side norms. The weights need not sum to one, and zeros in
the weights, table entries or individual real parts cause no problem. -/
theorem weighted_peak (T : Finset ι) (w : ι → ℝ) (I : ι → ℂ) (A B C : ι → ℝ)
    {d B₁ B₂ B₃ : ℝ} (hd : 0 < d) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃)
    (hw : ∀ i ∈ T, 0 ≤ w i) (ht : ∀ i ∈ T, ‖I i‖ ≤ A i * B i * C i)
    (h₁ : (∑ i ∈ T, w i * A i ^ 2) ≤ B₁) (h₂ : (∑ i ∈ T, w i * B i ^ 2) ≤ B₂)
    (h₃ : (∑ i ∈ T, w i * C i ^ 2) ≤ B₃) (hs : d ≤ ∑ i ∈ T, w i * (I i).re) :
    ∃ i ∈ T, d^3/(B₁*B₂*B₃) ≤ (I i).re := by
  let g i := (A i^2/B₁ + B i^2/B₂ + C i^2/B₃)/3
  have hg (i : ι) : 0 ≤ g i := by dsimp [g]; positivity
  have hbudget : (∑ i ∈ T, w i*g i) ≤ 1 := by
    calc (∑ i ∈ T, w i*g i) =
        (((∑ i ∈ T, w i * A i^2)/B₁ + (∑ i ∈ T, w i * B i^2)/B₂ +
          (∑ i ∈ T, w i * C i^2)/B₃)/3) := by
            simp only [g, mul_div_assoc', mul_add, sum_add_distrib, ← sum_div]
      _ ≤ (1+1+1)/3 := by
        gcongr <;> apply (div_le_one (by positivity)).mpr <;> assumption
      _ = 1 := by norm_num
  have hprice : (∑ i ∈ T, w i * (d * g i)) ≤ ∑ i ∈ T, w i * (I i).re := by
    calc (∑ i ∈ T, w i * (d * g i)) = d * ∑ i ∈ T, w i * g i := by
           rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ d * 1 := mul_le_mul_of_nonneg_left hbudget hd.le
      _ ≤ _ := by simpa using hs
  obtain ⟨i, hi, hp, hshare⟩ := positive_share T w (fun i => (I i).re) (fun i => d * g i) hw
    (fun i _ => mul_nonneg hd.le (hg i)) (hd.trans_le hs) hprice
  have hnorm := ((I i).re_le_norm).trans (ht i hi)
  have hsq : (I i).re^2 ≤ A i^2 * B i^2 * C i^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hp.le hnorm 2
  have hgm := amgm_cube (div_nonneg (sq_nonneg (A i)) hB₁.le)
    (div_nonneg (sq_nonneg (B i)) hB₂.le) (div_nonneg (sq_nonneg (C i)) hB₃.le)
  refine ⟨i, hi, le_of_mul_le_mul_right (a := A i^2 * B i^2 * C i^2) ?_
    ((sq_pos_of_pos hp).trans_le hsq)⟩
  calc d^3/(B₁*B₂*B₃) * (A i^2 * B i^2 * C i^2) =
      d^3 * ((A i^2/B₁)*(B i^2/B₂)*(C i^2/B₃)) := by ring
    _ ≤ d^3 * g i^3 := mul_le_mul_of_nonneg_left hgm (by positivity)
    _ = (d * g i)^3 := (mul_pow ..).symm
    _ ≤ (I i).re^3 := pow_le_pow_left₀ (mul_nonneg hd.le (hg i)) hshare 3
    _ = (I i).re * (I i).re^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hp.le

/-- Uniform finite averages. Empty grids are allowed (a positive response
then makes the macro identity impossible). -/
def avg (T : Finset ι) (f : ι → ℝ) : ℝ := (∑ k ∈ T, f k) / T.card

def avgC (T : Finset ι) (f : ι → ℂ) : ℂ := (∑ k ∈ T, f k) / T.card

@[simp] theorem re_avgC (T : Finset ι) (f : ι → ℂ) : (avgC T f).re = avg T (fun k => (f k).re) := by
  simpa only [avgC, avg, Complex.ofReal_natCast, Complex.re_sum] using
    Complex.div_ofReal_re (∑ k ∈ T, f k) (T.card : ℝ)

private lemma avg_weight (T : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ T, (1 / (T.card : ℝ)) * f i) = avg T f := by
  rw [← mul_sum, avg]; ring

/-- Split the two *unweighted* parity contributions and select one grid point.
The factor 8 is the cube of the parity cost, not a frequency/grid-size loss. -/
theorem parity_peak (T : Finset ι) (I : Fin 2 → ι → ℂ) (A B C : Fin 2 → ι → ℝ)
    {t Z B₁ B₂ B₃ : ℝ} (ht : 0 < t) (hZ : 0 < Z)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃)
    (htri : ∀ a, ∀ k ∈ T, ‖I a k‖ ≤ A a k * B a k * C a k)
    (h₁ : ∀ a, avg T (fun k => A a k ^ 2) ≤ B₁)
    (h₂ : ∀ a, avg T (fun k => B a k ^ 2) ≤ B₂)
    (h₃ : ∀ a, avg T (fun k => C a k ^ 2) ≤ B₃)
    (hs : t ≤ Z * ∑ a, avg T (fun k => (I a k).re)) :
    ∃ a, ∃ k ∈ T, (t/(2*Z))^3/(B₁*B₂*B₃) ≤ (I a k).re := by
  have hp : ∃ a, t/(2*Z) ≤ avg T (fun k => (I a k).re) := by
    by_contra! hn
    have h0 := (lt_div_iff₀ (by positivity)).mp (hn 0)
    have h1 := (lt_div_iff₀ (by positivity)).mp (hn 1)
    rw [Fin.sum_univ_two] at hs
    linarith
  obtain ⟨a, ha⟩ := hp
  refine ⟨a, weighted_peak T (fun _ => 1 / (T.card : ℝ)) (I a) (A a) (B a) (C a)
    (by positivity) hB₁ hB₂ hB₃ (fun _ _ => by positivity) (htri a) ?_ ?_ ?_ ?_⟩
  all_goals rw [avg_weight]
  · exact h₁ a
  · exact h₂ a
  · exact h₃ a
  · exact ha

/-- Exact physical scaling. Here `q₁*q₂*q₃=P²`, `N=U*Y`, and the per-parity
mean-square budgets have respectively the factors `qᵢ/N`. In particular no
power of `N` or inverse power of `P` survives in the selected height. -/
theorem macro_peak (T : Finset ι) (I : Fin 2 → ι → ℂ) (A B C : Fin 2 → ι → ℝ)
    {N U Y P q₁ q₂ q₃ E₁ E₂ E₃ t : ℝ} {S : ℂ}
    (hU : 0 < U) (hY : 0 < Y) (hP : 0 < P) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃)
    (hN : N = U*Y) (hq : q₁*q₂*q₃=P^2) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hE₃ : 0 < E₃)
    (ht : 0 < t) (hrich : t ≤ S.re)
    (hS : S = (N^3/(U^2*P) : ℝ) • ∑ a, avgC T (I a))
    (htri : ∀ a, ∀ k ∈ T, ‖I a k‖ ≤ A a k * B a k * C a k)
    (h₁ : ∀ a, avg T (fun k => A a k ^ 2) ≤ q₁ * E₁ / N)
    (h₂ : ∀ a, avg T (fun k => B a k ^ 2) ≤ q₂ * E₂ / N)
    (h₃ : ∀ a, avg T (fun k => C a k ^ 2) ≤ q₃ * E₃ / N) :
    ∃ a, ∃ k ∈ T, t^3 * P / (8 * Y^6 * E₁ * E₂ * E₃) ≤ (I a k).re := by
  subst N
  rw [hS, Complex.smul_re, smul_eq_mul, Complex.re_sum] at hrich
  simp only [re_avgC] at hrich
  obtain ⟨a, k, hk, h⟩ := parity_peak T I A B C ht (by positivity) (by positivity)
    (by positivity) (by positivity) htri h₁ h₂ h₃ hrich
  refine ⟨a, k, hk, le_trans (le_of_eq ?_) h⟩
  field_simp
  linear_combination 8 * hq

/-- Fourier data for one label. The weights are arbitrary integer waves; in
the chart they are the three same-parity unary derivatives. There is no
pointwise bound on the integer weights of the tested leg (index `0`). -/
structure Chart where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hab : a.Coprime b
  hac : a.Coprime c
  hbc : b.Coprime c
  flip : Fin 3 → Bool
  w : Fin 3 → Fin 2 → ℤ → ℂ

namespace Chart
open CombLift

variable (F : Chart)

abbrev P := F.a * F.b * F.c
abbrev factor (i : Fin 3) := ![F.a, F.b, F.c] i
abbrev q (i : Fin 3) := ![F.b*F.c, F.a*F.c, F.a*F.b] i

instance : NeZero F.a := ⟨F.ha.ne'⟩
instance : NeZero F.b := ⟨F.hb.ne'⟩
instance : NeZero F.c := ⟨F.hc.ne'⟩
instance (i : Fin 3) : NeZero (F.q i) := by fin_cases i <;> dsimp [q] <;> infer_instance
instance (i : Fin 3) : NeZero (F.factor i) := by fin_cases i <;> dsimp [factor] <;> infer_instance

theorem q_prod : F.q 0 * F.q 1 * F.q 2 = F.P^2 := by dsimp [q, P]; ring

theorem factor_mul_q (i : Fin 3) : F.factor i * F.q i = F.P := by
  fin_cases i <;> dsimp [factor, q, P] <;> ring

/-- Signed carrier (the `cᵢ` of the integer ternary equation). -/
def carrier (i : Fin 3) : ℝ := if F.flip i then -(F.factor i : ℝ) else (F.factor i : ℝ)

/-- All three arguments are this carrier times ONE common real `u`. -/
def W (N : ℕ) (X : Finset ℤ) (i : Fin 3) (p : Fin 2) (u : ℝ) : ℂ :=
  original N X (F.w i p) (F.carrier i * u)

/-- Canonical, signed, offset residue table, not a freely chosen approximant. -/
abbrev tab (N : ℕ) (X : Finset ℤ) (i : Fin 3) (p : Fin 2) (θ : ℝ) :=
  offsetTable (F.q i) (F.flip i) N X (F.w i p) θ

/-- Original diagonal row, with neither the heavy nor the two bounded sides truncated. -/
def I (N : ℕ) (X : Finset ℤ) (p : Fin 2) (θ : ℝ) : ℂ :=
  row F.P (orient _ (F.flip 0)) (orient _ (F.flip 1)) (orient _ (F.flip 2))
    (coeff (F.tab N X 0 p θ)) (coeff (F.tab N X 1 p θ)) (coeff (F.tab N X 2 p θ))

theorem coeff_eq_W (N : ℕ) (X : Finset ℤ) (i : Fin 3) (p : Fin 2) (θ : ℝ) (j : ℕ) :
    coeff (F.tab N X i p θ) (orient _ (F.flip i) j) = F.W N X i p ((θ+j)/F.P) := by
  rw [tab, coeff_offset, frequency_eq_carrier (F.factor_mul_q i), W, carrier, mul_div_assoc]

theorem I_eq_sum (N : ℕ) (X : Finset ℤ) (p : Fin 2) (θ : ℝ) :
    F.I N X p θ = ∑ j ∈ range F.P,
      F.W N X 0 p ((θ+j)/F.P) * F.W N X 1 p ((θ+j)/F.P) * F.W N X 2 p ((θ+j)/F.P) := by
  simp only [I, row, F.coeff_eq_W]

private theorem rms_eq_ell {q : ℕ} [NeZero q] (G : ZMod q → ℂ) : rms G = ell (coeff G) :=
  (ell_coeff G).symm

private theorem rms_sq {q : ℕ} [NeZero q] (G : ZMod q → ℂ) : rms G ^ 2 = meanSq G :=
  Real.sq_sqrt (by positivity)

theorem norm_I_le (N : ℕ) (X : Finset ℤ) (p : Fin 2) (θ : ℝ) :
    ‖F.I N X p θ‖ ≤ rms (F.tab N X 0 p θ) * rms (F.tab N X 1 p θ) * rms (F.tab N X 2 p θ) := by
  simp only [I, rms_eq_ell]
  exact norm_row_le F.hab F.hac F.hbc
    (orient _ (F.flip 0)) (orient _ (F.flip 1)) (orient _ (F.flip 2))
    (coeff (F.tab N X 0 p θ)) (coeff (F.tab N X 1 p θ)) (coeff (F.tab N X 2 p θ))

/-- Probability mean square of a discarded physical tail. It is only
necessary to evaluate this at indices `1` and `2`. -/
abbrev tailSq (N : ℕ) (X : Finset ℤ) (s : ℝ) (i : Fin 3) (p : Fin 2) (θ : ℝ) :=
  meanSq (tailTable s (F.tab N X i p θ))

/-- Usual pointwise coefficient cap from the original ℓ¹ mass. -/
theorem norm_W_le (N : ℕ) (X : Finset ℤ) (i : Fin 3) (p : Fin 2) (u : ℝ) :
    ‖F.W N X i p u‖ ≤ (∑ z ∈ X, ‖F.w i p z‖) / N := norm_original_le ..

/-- Chart version of `macro_peak`. The triangle bound is proved for these
actual tables; callers only provide the macro equality and averaged energies. -/
theorem rich_row (N : ℕ) (X : Finset ℤ) (T : Finset ι) (θ : ι → ℝ) (E : Fin 3 → ℝ)
    {S : ℂ} {U Y t : ℝ} (hU : 0 < U) (hY : 0 < Y) (hN : (N:ℝ) = U*Y)
    (hE : ∀ i, 0 < E i) (ht : 0 < t) (hrich : t ≤ S.re)
    (hS : S = ((N:ℝ)^3 / (U^2*F.P)) • ∑ p, avgC T (fun k => F.I N X p (θ k)))
    (heng : ∀ i p, avg T (fun k => meanSq (F.tab N X i p (θ k))) ≤ F.q i * E i / N) :
    ∃ p, ∃ k ∈ T, t^3*F.P/(8*Y^6*E 0*E 1*E 2) ≤ (F.I N X p (θ k)).re := by
  have hp : 0 < F.P := Nat.mul_pos (Nat.mul_pos F.ha F.hb) F.hc
  apply macro_peak T _ (fun p k => rms (F.tab N X 0 p (θ k)))
    (fun p k => rms (F.tab N X 1 p (θ k))) (fun p k => rms (F.tab N X 2 p (θ k)))
    hU hY (by exact_mod_cast hp) (Nat.cast_pos.mpr (NeZero.pos (F.q 0)))
    (Nat.cast_pos.mpr (NeZero.pos (F.q 1))) (Nat.cast_pos.mpr (NeZero.pos (F.q 2))) hN
    (by exact_mod_cast F.q_prod) (hE 0) (hE 1) (hE 2) ht hrich hS
    (fun p k _ => F.norm_I_le N X p (θ k))
  all_goals intro p; simpa only [rms_sq] using heng _ p

/-- At one selected row both bounded sides retain their `s` teeth and the
tested side is original. We keep the *signed product* conclusion as well
as all three original heights. -/
def Peaks (N : ℕ) (X : Finset ℤ) (s B H : ℝ) (p : Fin 2) (u : ℝ) : Prop :=
  s ≤ ‖F.W N X 1 p u‖ ∧ s ≤ ‖F.W N X 2 p u‖ ∧
  B ≤ (F.W N X 0 p u * F.W N X 1 p u * F.W N X 2 p u).re ∧
  ∀ i, H ≤ ‖F.W N X i p u‖

/-- The price of the two deleted tails, in the physical RMS normalization.
The tested side is charged just once, at the *square root* of its energy. -/
def tailPrice (C : Fin 3 → ℝ) (τ : ℝ) : ℝ :=
  Real.sqrt (C 0) * (τ * Real.sqrt (C 2) + Real.sqrt (C 1) * τ)

/-- The endpoint on a selected row. The proof telescopes the two masks,
applies the CRT triangle inequality, counts compatible registers by lcm
injectivity and Parseval, then maximizes the *real part* of an original
summand. The same maximizing `j` gives all the conclusions in `Peaks`. -/
theorem peaks_of_row (N : ℕ) (X : Finset ℤ) (p : Fin 2) (θ : ℝ) (C : Fin 3 → ℝ)
    {s D M τ : ℝ} (hs : 0 < s) (hD : 0 < D) (hM : 0 < M) (hτ : 0 ≤ τ)
    (hC₁ : 0 < C 1) (hC₂ : 0 < C 2)
    (hmass : ∀ i, (∑ z ∈ X, ‖F.w i p z‖)/N ≤ M)
    (hcap : ∀ i, meanSq (F.tab N X i p θ) ≤ C i)
    (ht₁ : F.tailSq N X s 1 p θ ≤ τ^2) (ht₂ : F.tailSq N X s 2 p θ ≤ τ^2)
    (hrow : D + tailPrice C τ ≤ (F.I N X p θ).re) :
    ∃ j < F.P, F.Peaks N X s (D*s^4/(C 1*C 2)) (D*s^4/(C 1*C 2*M^2)) p ((θ+j)/F.P) := by
  let G (i) := F.tab N X i p θ
  let A (i) := coeff (G i)
  let e (i) := orient (F.q i) (F.flip i)
  let T₁ := teeth s (A 1)
  let T₂ := teeth s (A 2)
  let J := joint F.P (e 1) (e 2) T₁ T₂
  let R := row F.P (e 0) (e 1) (e 2) (A 0) (mask T₁ (A 1)) (mask T₂ (A 2))
  let u (j : ℕ) := (θ + j) / F.P
  let W (i : Fin 3) (j : ℕ) := F.W N X i p (u j)
  let Z (j : ℕ) := W 0 j * W 1 j * W 2 j
  have hW (i : Fin 3) (j : ℕ) : A i (e i j) = W i j := F.coeff_eq_W ..
  have hsum : R = ∑ j ∈ J, Z j := by
    dsimp only [R]; rw [row_mask_eq_sum_joint]; simp only [J, Z, hW]
  have hnorm (i) : ell (A i) ≤ Real.sqrt (C i) :=
    (rms_eq_ell (G i)).symm.le.trans (Real.sqrt_le_sqrt (hcap i))
  have ht (i : Fin 3) (hh : F.tailSq N X s i p θ ≤ τ^2) :
      ell (A i - mask (teeth s (A i)) (A i)) ≤ τ := by
    rw [← coeff_tailTable, ← rms_eq_ell]
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq hτ)
  have hdif : ‖F.I N X p θ - R‖ ≤ tailPrice C τ := by
    exact (norm_row_sub_mask_le F.hab F.hac F.hbc (e 0) (e 1) (e 2) (A 0) (A 1) (A 2) T₁ T₂).trans
      (mul_le_mul (hnorm 0) (add_le_add
        (mul_le_mul (ht 1 ht₁) (hnorm 2) (ell_nonneg _) hτ)
        (mul_le_mul (hnorm 1) (ht 2 ht₂) (ell_nonneg _) (Real.sqrt_nonneg _)))
        (add_nonneg (mul_nonneg (ell_nonneg _) (ell_nonneg _)) (mul_nonneg (ell_nonneg _) (ell_nonneg _)))
        (Real.sqrt_nonneg _))
  have hRe := ((F.I N X p θ - R).re_le_norm).trans hdif
  rw [Complex.sub_re] at hRe
  have hr : D ≤ ∑ j ∈ J, (Z j).re := by rw [← Complex.re_sum, ← hsum]; linarith
  have hne : J.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hr
    exact hD.not_ge hr
  obtain ⟨j, hj, hmax⟩ := J.exists_max_image (fun k => (Z k).re) hne
  have hbig : D ≤ (J.card : ℝ) * (Z j).re := hr.trans <| calc
    (∑ k ∈ J, (Z k).re) ≤ ∑ _k ∈ J, (Z j).re := sum_le_sum hmax
    _ = _ := by simp
  have hpos : 0 < (Z j).re := by
    by_contra! hnon
    exact hD.not_ge (hbig.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hnon))
  have hlcm : Nat.lcm (F.q 1) (F.q 2) = F.P := by
    change Nat.lcm (F.a * F.c) (F.a * F.b) = F.a * F.b * F.c
    rw [Nat.lcm_mul_left, F.hbc.symm.lcm_eq_mul]; ac_rfl
  have hcard : (J.card : ℝ) ≤ C 1 * C 2 / s^4 := card_joint_teeth_le hlcm (e 1) (e 2) (A 1) (A 2) hs
    ((parseval_coeff (G 1)).le.trans (hcap 1)) ((parseval_coeff (G 2)).le.trans (hcap 2))
  have hprod : D*s^4/(C 1*C 2) ≤ (Z j).re := by
    have h := hbig.trans (mul_le_mul_of_nonneg_right hcard hpos.le)
    apply (div_le_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div] at h
    have := (le_div_iff₀ (by positivity)).mp h
    linarith
  obtain ⟨hjP, h₁, h₂⟩ := mem_joint.mp hj
  have hscale : D*s^4/(C 1*C 2*M^2) = D*s^4/(C 1*C 2)/M^2 := by ring
  have hWcap (i : Fin 3) : ‖W i j‖ ≤ M := (F.norm_W_le ..).trans (hmass i)
  have hprod' := hprod.trans (Z j).re_le_norm
  simp only [Z, norm_mul] at hprod'
  refine ⟨j, hjP, ?_, ?_, hprod, ?_⟩
  · change s ≤ ‖W 1 j‖
    rw [← hW]; exact mem_teeth.mp h₁
  · change s ≤ ‖W 2 j‖
    rw [← hW]; exact mem_teeth.mp h₂
  · intro i
    rw [hscale, div_le_iff₀ (sq_pos_of_pos hM)]
    apply hprod'.trans
    change ‖W 0 j‖ * ‖W 1 j‖ * ‖W 2 j‖ ≤ ‖W i j‖ * M^2
    fin_cases i
    · calc _ ≤ ‖W 0 j‖ * M * M := by gcongr <;> apply hWcap
           _ = ‖W 0 j‖ * M^2 := by ring
    · calc _ ≤ M * ‖W 1 j‖ * M := by gcongr <;> apply hWcap
           _ = ‖W 1 j‖ * M^2 := by ring
    · calc _ ≤ M * M * ‖W 2 j‖ := by gcongr <;> apply hWcap
           _ = ‖W 2 j‖ * M^2 := by ring

/-- The tail-energy interface to a Cartesian sieve: only original coefficients
of strict height `< s` occur, in an *unnormalized* frequency sum. -/
theorem tailSq_eq (N : ℕ) (X : Finset ℤ) (s : ℝ) (i : Fin 3) (p : Fin 2) (θ : ℝ) :
    F.tailSq N X s i p θ = ∑ r : ZMod (F.q i) with ‖coeff (F.tab N X i p θ) r‖ < s,
      ‖coeff (F.tab N X i p θ) r‖ ^ 2 := by
  let G := F.tab N X i p θ
  change meanSq (tailTable s G) = ∑ r : ZMod (F.q i) with ‖coeff G r‖ < s, ‖coeff G r‖^2
  trans ∑ r, ‖coeff (tailTable s G) r‖^2
  · exact (parseval_coeff _).symm
  rw [coeff_tailTable, sum_filter]
  apply sum_congr rfl; intro r _
  by_cases h : ‖coeff G r‖ < s
  · simp [mask, h.not_ge, h]
  · simp [mask, le_of_not_gt h, h]

/-- For parity-restricted derivatives, `W` is definitionally the original
Wigner sum of that parity wave in the normalization of `E773.mean`. -/
theorem W_derivative {Y : ℕ} {i : Fin 3} {p : Fin 2} {f : Wave} {h : ℤ}
    (hw : ∀ z ∈ rootBox Y, F.w i p z = f (z+h) * star (f z)) (u : ℝ) :
    F.W (rootN Y) (rootBox Y) i p u =
      mean Y (fun z => f (z+h) * star (f z) * E773.e ((F.carrier i * u) * (z:ℝ))) := by
  unfold W original mean
  congr 1; exact sum_congr rfl fun z hz => by rw [hw z hz]; rfl

end Chart

/-- Markov for *two* squared tail costs. The values of both functions may
depend arbitrarily on any previously chosen data for their labels. -/
theorem trim_two (R : Finset ι) (b c : ι → ℝ) {T S₁ S₂ : ℝ} (hT : 0 < T)
    (hb : ∀ l ∈ R, 0 ≤ b l) (hc : ∀ l ∈ R, 0 ≤ c l)
    (hs₁ : (∑ l ∈ R, b l) ≤ S₁) (hs₂ : (∑ l ∈ R, c l) ≤ S₂) :
    ∃ G ⊆ R, (R.card:ℝ) - (S₁+S₂)/T ≤ G.card ∧ ∀ l ∈ G, b l ≤ T ∧ c l ≤ T := by
  classical
  let Good l := b l ≤ T ∧ c l ≤ T
  let Bad := R.filter (fun l => ¬Good l)
  have hbad : (Bad.card:ℝ) * T ≤ S₁+S₂ := by
    calc (Bad.card:ℝ) * T = ∑ _l ∈ Bad, T := by simp
      _ ≤ ∑ l ∈ Bad, (b l + c l) := by
        apply sum_le_sum; intro l hl
        obtain ⟨hlR, hn⟩ := mem_filter.mp hl
        change ¬(b l ≤ T ∧ c l ≤ T) at hn
        by_cases h : b l ≤ T
        · have := lt_of_not_ge fun h' => hn ⟨h,h'⟩
          linarith [hb l hlR]
        · linarith [hc l hlR]
      _ ≤ ∑ l ∈ R, (b l + c l) := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
            (fun l hl _ => add_nonneg (hb l hl) (hc l hl))
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hs₁ hs₂
  have hbcard := (le_div_iff₀ hT).mpr hbad
  have hsplit : ((R.filter Good).card:ℝ) + Bad.card = R.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := R) Good
  exact ⟨R.filter Good, filter_subset .., by linarith, fun _ h => (mem_filter.mp h).2⟩

private theorem large_parity (R : Finset ι) (p : ι → Fin 2) :
    ∃ a : Fin 2, R.card ≤ 2*(R.filter (fun l => p l = a)).card := by
  have h := sum_fiberwise R p (fun _ => (1:ℕ))
  simp only [Fin.sum_univ_two, sum_const, smul_eq_mul, mul_one] at h
  by_contra! hlt
  have := hlt 0
  have := hlt 1
  omega

/-- **Adaptive common-peak theorem.** Both the chart/permutation/moduli and
the macro grid may vary with `l`. First pick a signed row on *each* rich
label, then fix a common parity and invoke the two sieve estimates at the
resulting offset function. No single globally good offset is assumed. -/
theorem adaptive_peaks {κ : Type*} (R : Finset ι) (F : ι → Chart) (N : ℕ) (X : Finset ℤ)
    (T : ι → Finset κ) (θ : ι → κ → ℝ) (S : ι → ℂ) (E : ι → Fin 3 → ℝ) (C : Fin 3 → ℝ)
    {U Y t s D M τ B₁ B₂ : ℝ} (hU : 0 < U) (hY : 0 < Y) (hN : (N:ℝ)=U*Y)
    (ht : 0 < t) (hs : 0 < s) (hD : 0 < D) (hM : 0 < M) (hτ : 0 < τ)
    (hC₁ : 0 < C 1) (hC₂ : 0 < C 2) (hE : ∀ l ∈ R, ∀ i, 0 < E l i)
    (hrich : ∀ l ∈ R, t ≤ (S l).re)
    (hS : ∀ l ∈ R, S l = ((N:ℝ)^3/(U^2*(F l).P)) •
      ∑ p, avgC (T l) (fun k => (F l).I N X p (θ l k)))
    (heng : ∀ l ∈ R, ∀ i p, avg (T l) (fun k => CombLift.meanSq ((F l).tab N X i p (θ l k))) ≤
      (F l).q i * E l i / N)
    (hmass : ∀ l ∈ R, ∀ i p, (∑ z ∈ X, ‖(F l).w i p z‖)/N ≤ M)
    (hcap : ∀ l ∈ R, ∀ i p, ∀ k ∈ T l, CombLift.meanSq ((F l).tab N X i p (θ l k)) ≤ C i)
    (hprice : ∀ l ∈ R, D + Chart.tailPrice C τ ≤ t^3*(F l).P/(8*Y^6*E l 0*E l 1*E l 2))
    (hsieve : ∀ (p : Fin 2) (ω : ι → ℝ), (∀ l ∈ R, ∃ k ∈ T l, ω l = θ l k) →
      (∑ l ∈ R, (F l).tailSq N X s 1 p (ω l)) ≤ B₁ ∧
      (∑ l ∈ R, (F l).tailSq N X s 2 p (ω l)) ≤ B₂) :
    ∃ p : Fin 2, ∃ G ⊆ R, (R.card:ℝ)/2 - (B₁+B₂)/τ^2 ≤ G.card ∧ ∀ l ∈ G, ∃ k ∈ T l,
      t^3*(F l).P/(8*Y^6*E l 0*E l 1*E l 2) ≤ ((F l).I N X p (θ l k)).re ∧
      ∃ j < (F l).P, (F l).Peaks N X s (D*s^4/(C 1*C 2)) (D*s^4/(C 1*C 2*M^2)) p
        ((θ l k+j)/(F l).P) := by
  classical
  have hsel : ∀ l ∈ R, ∃ p : Fin 2, ∃ ω : ℝ, (∃ k ∈ T l, ω = θ l k) ∧
      t^3*(F l).P/(8*Y^6*E l 0*E l 1*E l 2) ≤ ((F l).I N X p ω).re := by
    intro l hl
    obtain ⟨p,k,hk,hr⟩ := (F l).rich_row N X (T l) (θ l) (E l) hU hY hN (hE l hl) ht
      (hrich l hl) (hS l hl) (heng l hl)
    exact ⟨p, θ l k, ⟨k, hk, rfl⟩, hr⟩
  choose! tag ω hx hopen using hsel
  obtain ⟨p, hp⟩ := large_parity R tag
  let L := R.filter (fun l => tag l = p)
  have hLR : L ⊆ R := filter_subset ..
  have hL : (R.card:ℝ) ≤ 2*L.card := by exact_mod_cast hp
  let cost (i : Fin 3) (l : ι) := (F l).tailSq N X s i p (ω l)
  have hn (i l) : 0 ≤ cost i l := by dsimp [cost, Chart.tailSq]; positivity
  have hsub (i) : (∑ l ∈ L, cost i l) ≤ ∑ l ∈ R, cost i l :=
    sum_le_sum_of_subset_of_nonneg hLR (fun l _ _ => hn i l)
  obtain ⟨h₁, h₂⟩ := hsieve p ω hx
  obtain ⟨G, hGL, hsize, hgood⟩ := trim_two L (cost 1) (cost 2) (sq_pos_of_pos hτ)
    (fun l _ => hn 1 l) (fun l _ => hn 2 l) ((hsub 1).trans h₁) ((hsub 2).trans h₂)
  refine ⟨p, G, hGL.trans hLR, by linarith, ?_⟩
  intro l hl
  have hlR := hLR (hGL hl)
  have htag : tag l = p := (mem_filter.mp (hGL hl)).2
  obtain ⟨k, hk, he⟩ := hx l hlR
  have hrow := hopen l hlR
  rw [htag, he] at hrow
  obtain ⟨hb,hc⟩ := hgood l hl
  dsimp only [cost] at hb hc
  rw [he] at hb hc
  exact ⟨k, hk, hrow, (F l).peaks_of_row N X p (θ l k) C hs hD hM hτ.le hC₁ hC₂
    (fun i => hmass l hlR i p) (fun i => hcap l hlR i p k hk) hb hc ((hprice l hlR).trans hrow)⟩

namespace Table
open CombLift

/-- Residue occupancy costs at most one extra point beyond the interval span
in units of the progression length. Both endpoints and signed roots are allowed. -/
theorem card_residue_mul {N q : ℕ} [NeZero q] {X : Finset ℤ}
    (hX : X ⊆ Icc (-(N:ℤ)) N) (r : ZMod q) :
    (X.filter (fun z : ℤ => (z : ZMod q) = r)).card * q ≤ 2*N+q := by
  let A := X.filter fun z : ℤ => (z : ZMod q) = r
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    have ha : a ∈ A := A.min'_mem hA
    have hbox {z} (hz : z ∈ A) := mem_Icc.mp (hX (mem_filter.mp hz).1)
    have hd {z} (hz : z ∈ A) : (q:ℤ) ∣ z-a := (ZMod.intCast_eq_intCast_iff_dvd_sub a z q).mp
      ((mem_filter.mp ha).2.trans (mem_filter.mp hz).2.symm)
    let L := 2*N/q
    have hcnt : A.card ≤ (Icc (0:ℤ) (L:ℤ)).card := by
      apply card_le_card_of_injOn fun z : ℤ => (z-a)/(q:ℤ)
      · intro z hz
        apply mem_Icc.mpr
        have hq : 0 < (q:ℤ) := by exact_mod_cast NeZero.pos q
        refine ⟨Int.ediv_nonneg (sub_nonneg.mpr (A.min'_le z hz)) hq.le, ?_⟩
        simp only [L, Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
        exact Int.ediv_le_ediv hq (by linarith [(hbox hz).2, (hbox ha).1])
      · intro x hx y hy he
        change (x-a)/(q:ℤ) = (y-a)/(q:ℤ) at he
        have hh := congrArg (· * (q:ℤ)) he
        simpa only [Int.ediv_mul_cancel (hd hx), Int.ediv_mul_cancel (hd hy), sub_left_inj] using hh
    have hlen : A.card ≤ L+1 := by simpa [Int.card_Icc] using hcnt
    calc A.card*q ≤ (L+1)*q := Nat.mul_le_mul_right _ hlen
      _ ≤ 2*N+q := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right (by simpa only [L, Nat.mul_comm q] using Nat.mul_div_le (2*N) q) q
  · change A.card * q ≤ _; simp [not_nonempty_iff_eq_empty.mp hA]

/-- Progression Cauchy--Schwarz for an offset table, uniform in the real
offset and sign. The occupancy hypothesis is a count on the integer support,
not a bound on table values. -/
theorem offset_meanSq_le {N q : ℕ} [NeZero q] (flip : Bool) (X : Finset ℤ) (w : ℤ → ℂ)
    (θ K : ℝ) (hN : 0 < N) (hocc : ∀ r : ZMod q,
      ((X.filter (fun z : ℤ => (z : ZMod q) = r)).card : ℝ)*q ≤ K*N) :
    meanSq (offsetTable q flip N X w θ) ≤ K * ((∑ z ∈ X, ‖w z‖^2) / N) := by
  let A (r : ZMod q) := X.filter fun z : ℤ => (z : ZMod q) = r
  let v (z : ℤ) := w z * phase (frequency q flip θ * (z:ℝ))
  have hn (z) : ‖v z‖ = ‖w z‖ := by simp [v]
  have cs (r : ZMod q) : ‖∑ z ∈ A r, v z‖^2 ≤ (A r).card * ∑ z ∈ A r, ‖w z‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    simpa only [hn,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq (A r) (fun _ => (1:ℝ)) (fun z => ‖w z‖)
  have h (r : ZMod q) : ‖offsetTable q flip N X w θ r‖^2 ≤
      ((q:ℝ)*K/N) * ∑ z ∈ A r, ‖w z‖^2 := calc
    _ = ((q:ℝ)/N)^2 * ‖∑ z ∈ A r, v z‖^2 := by
          simp only [offsetTable,classTable,A,v,norm_mul,norm_div,Complex.norm_natCast,mul_pow]
    _ ≤ ((q:ℝ)/N)^2 * ((A r).card * ∑ z ∈ A r, ‖w z‖^2) := by gcongr; exact cs r
    _ = ((q:ℝ)/N^2) * ((A r).card * (q:ℝ)) * ∑ z ∈ A r, ‖w z‖^2 := by ring
    _ ≤ ((q:ℝ)/N^2) * (K*N) * ∑ z ∈ A r, ‖w z‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hocc r) (by positivity)) (by positivity)
    _ = _ := by field_simp
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))).mpr
  calc _ ≤ ∑ r : ZMod q, ((q:ℝ)*K/N) * ∑ z ∈ A r, ‖w z‖^2 := sum_le_sum fun r _ => h r
    _ = _ := by rw [← mul_sum]; dsimp only [A]; rw [sum_fiberwise]; ring

/-- For the signed box and `q ≤ N` the uniform table *squared* norm costs
just three times the physical energy (even for unbounded integer weights). -/
theorem offset_meanSq_box {N q : ℕ} [NeZero q] (flip : Bool) {X : Finset ℤ} (w : ℤ → ℂ)
    (θ : ℝ) (hX : X ⊆ Icc (-(N:ℤ)) N) (hq : q ≤ N) :
    meanSq (offsetTable q flip N X w θ) ≤ 3 * ((∑ z ∈ X, ‖w z‖^2) / N) := by
  apply offset_meanSq_le _ _ _ _ _ ((NeZero.pos q).trans_le hq)
  intro r
  have h : (X.filter (fun z : ℤ => (z : ZMod q) = r)).card * q ≤ 3*N := (card_residue_mul hX r).trans (by omega)
  exact_mod_cast h

private lemma sum_residues {q : ℕ} [NeZero q] (v : ZMod q → ℝ) :
    (∑ j ∈ range q, v (j:ZMod q)) = ∑ r, v r := by
  apply sum_bij (fun (j : ℕ) _ => (j:ZMod q)) (fun _ _ => mem_univ _)
  · intro i hi j hj h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val h
  · exact fun r _ => ⟨r.val, mem_range.mpr r.val_lt, ZMod.natCast_zmod_val r⟩
  · exact fun _ _ => rfl

/-- The finite comb Parseval identity in original, signed frequencies. -/
theorem comb_energy (q : ℕ) [NeZero q] (flip : Bool) (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ) (θ : ℝ) :
    (∑ j ∈ range q, ‖original N X w (frequency q flip (θ+j))‖^2) =
      meanSq (offsetTable q flip N X w θ) := by
  let G := offsetTable q flip N X w θ
  calc _ = ∑ j ∈ range q, ‖coeff G (orient q flip j)‖^2 := by simp only [G, coeff_offset]
    _ = ∑ r : ZMod q, ‖coeff G (orient q flip r)‖^2 :=
      sum_residues (fun r : ZMod q => ‖coeff G (orient q flip r)‖^2)
    _ = ∑ r : ZMod q, ‖coeff G r‖^2 := Equiv.sum_comp (orient q flip) (fun r => ‖coeff G r‖^2)
    _ = _ := parseval_coeff G

/-- Parseval for an alias-free register: every residue on the support
contains at most one term. The offset and its orientation do not change energy. -/
theorem meanSq_of_inj {Q : ℕ} [NeZero Q] (flip : Bool) (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ)
    (θ : ℝ) (hinj : Set.InjOn (fun z : ℤ => (z : ZMod Q)) (X : Set ℤ)) :
    meanSq (offsetTable Q flip N X w θ) = (Q:ℝ)/N^2 * ∑ z ∈ X, ‖w z‖^2 := by
  let A (r : ZMod Q) := X.filter fun z : ℤ => (z:ZMod Q) = r
  have ht (r : ZMod Q) : ‖offsetTable Q flip N X w θ r‖^2 =
      ((Q:ℝ)/N)^2 * ∑ z ∈ A r, ‖w z‖^2 := by
    by_cases hn : (A r).Nonempty
    · obtain ⟨a, ha⟩ := hn
      have he : A r = {a} := by
        ext z; rw [mem_singleton]; constructor
        · intro hz
          exact hinj (mem_filter.mp hz).1 (mem_filter.mp ha).1 ((mem_filter.mp hz).2.trans (mem_filter.mp ha).2.symm)
        · rintro rfl; exact ha
      change ‖(Q:ℂ)/N * ∑ z ∈ A r, w z * phase _‖^2 = _
      rw [he]; simp only [sum_singleton, norm_mul, norm_div, Complex.norm_natCast, norm_phase, mul_one, mul_pow]
    · change ‖(Q:ℂ)/N * ∑ z ∈ A r, w z * phase _‖^2 = _
      simp [not_nonempty_iff_eq_empty.mp hn]
  unfold meanSq
  simp_rw [ht]
  rw [← mul_sum, show (∑ r, ∑ z ∈ A r, ‖w z‖^2) = ∑ z ∈ X, ‖w z‖^2 from sum_fiberwise ..]
  have hQ : (Q:ℝ) ≠ 0 := NeZero.ne _
  by_cases hN : (N:ℝ) = 0
  · simp [hN]
  · field_simp

private lemma sum_blocks (q D : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range q, ∑ k ∈ range D, f (j*D+k)) = ∑ n ∈ range (q*D), f n := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

/-- Exact macro-grid progression Parseval. Unlike the pointwise bound,
this average has the *small* factor `q/N`; it is the key to retaining the
normalization in `macro_peak`. No parity or unit-bound assumption. -/
theorem offset_grid_energy {q D : ℕ} [NeZero q] [NeZero D] (flip : Bool)
    (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ)
    (hinj : Set.InjOn (fun z : ℤ => (z : ZMod (q*D))) (X : Set ℤ)) :
    avg (range D) (fun k => meanSq (offsetTable q flip N X w ((k:ℝ)/D))) =
      (q:ℝ) * ((∑ z ∈ X, ‖w z‖^2) / N) / N := by
  have hD : (D:ℝ) ≠ 0 := NeZero.ne _
  have hq : (q:ℝ) ≠ 0 := NeZero.ne _
  have hf (j k : ℕ) : frequency q flip ((k:ℝ)/D+j) = frequency (q*D) flip (0+(j*D+k:ℕ)) := by
    cases flip <;> simp only [frequency, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, zero_add] <;>
      field_simp <;> ring
  unfold avg; rw [card_range]
  have hsum : (∑ k ∈ range D, meanSq (offsetTable q flip N X w ((k:ℝ)/D))) =
      meanSq (offsetTable (q*D) flip N X w 0) := by
    simp_rw [← comb_energy q flip N X w]
    rw [sum_comm]; simp_rw [hf]
    exact (sum_blocks q D (fun j => ‖original N X w (frequency (q*D) flip (0+(j:ℝ)))‖^2)).trans
      (comb_energy (q*D) flip N X w 0)
  rw [hsum, meanSq_of_inj _ _ _ _ _ hinj, Nat.cast_mul]
  by_cases hN : (N:ℝ) = 0
  · simp [hN]
  · field_simp

/-- Alias-free on a signed box whenever its diameter is strictly smaller
than the complete Fourier mesh. In particular one can use `D=2*N+1`. -/
theorem injOn_box {N Q : ℕ} {X : Finset ℤ} (hX : X ⊆ Icc (-(N:ℤ)) N) (hQ : 2*N < Q) :
    Set.InjOn (fun z : ℤ => (z : ZMod Q)) (X : Set ℤ) := by
  intro x hx y hy hxy
  have hx' := mem_Icc.mp (hX hx)
  have hy' := mem_Icc.mp (hX hy)
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub x y Q).mp hxy
  have hQ' : 2*(N:ℤ) < (Q:ℤ) := by exact_mod_cast hQ
  by_cases hle : x ≤ y
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ y-x) (by omega : y-x < (Q:ℤ)) h
    omega
  · have h' : (Q:ℤ) ∣ x-y := (ZMod.intCast_eq_intCast_iff_dvd_sub y x Q).mp hxy.symm
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ x-y) (by omega : x-y < (Q:ℤ)) h'
    omega

end Table

/-- Finite grid endpoint with *only original integer mass/energy bounds*.
The only chart identity is the exact macro sum `hS`. The only analytic
input on small teeth is the bounded-input sieve `hsieve`, used at a fixed
parity and offsets chosen separately on each label. The pointwise and the
averaged table estimates are conclusions of progression CS and Parseval. -/
theorem grid_peaks (R : Finset ι) (F : ι → Chart) (N : ℕ) (X : Finset ℤ) (L : ι → ℕ)
    (S : ι → ℂ) (E : Fin 3 → ℝ) {U Y t s D M τ B₁ B₂ : ℝ}
    (hU : 0 < U) (hY : 0 < Y) (hN : (N:ℝ)=U*Y) (ht : 0 < t) (hs : 0 < s)
    (hD : 0 < D) (hM : 0 < M) (hτ : 0 < τ) (hE : ∀ i, 0 < E i)
    (hX : X ⊆ Icc (-(N:ℤ)) N) (hq : ∀ l ∈ R, ∀ i, (F l).q i ≤ N)
    (hmesh : ∀ l ∈ R, ∀ i, 2*N < (F l).q i * L l)
    (hrich : ∀ l ∈ R, t ≤ (S l).re)
    (hS : ∀ l ∈ R, S l = ((N:ℝ)^3/(U^2*(F l).P)) • ∑ p,
      avgC (range (L l)) (fun k => (F l).I N X p ((k:ℝ)/L l)))
    (hen : ∀ l ∈ R, ∀ i p, (∑ z ∈ X, ‖(F l).w i p z‖^2)/N ≤ E i)
    (hmass : ∀ l ∈ R, ∀ i p, (∑ z ∈ X, ‖(F l).w i p z‖)/N ≤ M)
    (hprice : ∀ l ∈ R, D + Chart.tailPrice (fun i => 3*E i) τ ≤ t^3*(F l).P/(8*Y^6*E 0*E 1*E 2))
    (hsieve : ∀ (p : Fin 2) (ω : ι → ℝ), (∀ l ∈ R, ∃ k < L l, ω l = (k:ℝ)/L l) →
      (∑ l ∈ R, (F l).tailSq N X s 1 p (ω l)) ≤ B₁ ∧
      (∑ l ∈ R, (F l).tailSq N X s 2 p (ω l)) ≤ B₂) :
    ∃ p : Fin 2, ∃ G ⊆ R, (R.card:ℝ)/2 - (B₁+B₂)/τ^2 ≤ G.card ∧ ∀ l ∈ G, ∃ k < L l,
      t^3*(F l).P/(8*Y^6*E 0*E 1*E 2) ≤ ((F l).I N X p ((k:ℝ)/L l)).re ∧
      ∃ j < (F l).P, (F l).Peaks N X s (D*s^4/(3*E 1*(3*E 2)))
        (D*s^4/(3*E 1*(3*E 2)*M^2)) p (((k:ℝ)/L l+j)/(F l).P) := by
  let T l := range (L l)
  let θ (l : ι) (k : ℕ) := (k:ℝ)/L l
  let C (i : Fin 3) := 3*E i
  have hc i : 0 < C i := mul_pos (by norm_num) (hE i)
  have hsum (l) (hl : l ∈ R) (i p) :
      avg (T l) (fun k => CombLift.meanSq ((F l).tab N X i p (θ l k))) ≤ (F l).q i * E i / N := by
    have : NeZero (L l) := ⟨fun he => by have h := hmesh l hl i; simp [he] at h⟩
    dsimp only [T, θ, Chart.tab]
    rw [Table.offset_grid_energy _ _ _ _ (Table.injOn_box hX (hmesh l hl i))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hen l hl i p) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hcaps (l) (hl : l ∈ R) (i p k) : CombLift.meanSq ((F l).tab N X i p (θ l k)) ≤ C i :=
    (Table.offset_meanSq_box _ _ _ hX (hq l hl i)).trans (mul_le_mul_of_nonneg_left (hen l hl i p) (by norm_num))
  simpa only [T, θ, C, mem_range] using adaptive_peaks R F N X T θ S (fun _ => E) C hU hY hN ht hs
    hD hM hτ (hc 1) (hc 2) (fun _ _ => hE) hrich hS hsum hmass (fun l hl i p k _ => hcaps l hl i p k)
    hprice (fun p ω hh => hsieve p ω (by simpa only [T, θ, mem_range] using hh))

/-- Simplification of the tail price in `grid_peaks` at energies `(E,1,1)`:
the tested weight costs `√E`, not `E`, and its spectrum is never cut. -/
theorem tailPrice_one {E : ℝ} (τ : ℝ) :
    Chart.tailPrice (fun i => 3 * ![E, (1:ℝ), 1] i) τ = 6 * Real.sqrt E * τ := by
  change Real.sqrt (3*E) * (τ * Real.sqrt (3*1) + Real.sqrt (3*1) * τ) = _
  rw [mul_one, Real.sqrt_mul (by norm_num)]
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (2 * Real.sqrt E * τ) * h

/-- One convenient polynomial budget for the one-heavy case. A response
`t ≥ 1/K`, spacing `P/Y⁶ ≥ 1/K`, and energy `E ≤ K` suffice with room
`D=1/(16K⁵)` after deleting tails of RMS `τ=1/(96K⁶)`. -/
theorem oneHeavy_room {E K Y P t : ℝ} (hE : 0 < E) (hK : 1 ≤ K) (hEK : E ≤ K)
    (hY : 0 < Y) (hP : 0 < P) (hsep : Y^6 ≤ K*P) (ht : 1 ≤ t*K) :
    1/(16*K^5) + Chart.tailPrice (fun i => 3 * ![E, (1:ℝ), 1] i) (1/(96*K^6)) ≤
      t^3*P/(8*Y^6*E) := by
  have hk := zero_lt_one.trans_le hK
  have hpeak : 1/(8*K^5) ≤ t^3*P/(8*Y^6*E) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc 1 * (8*Y^6*E) ≤ 8*(K*P)*K := by rw [one_mul]; gcongr
      _ = 1^3 * (8*(K*P)*K) := by ring
      _ ≤ (t*K)^3 * (8*(K*P)*K) := by gcongr
      _ = _ := by ring
  have hs : Real.sqrt E ≤ K := (Real.sqrt_le_sqrt (hEK.trans (by nlinarith [sq_nonneg (K-1)] : K ≤ K^2))).trans_eq
    (Real.sqrt_sq hk.le)
  rw [tailPrice_one]
  apply le_trans _ hpeak
  calc _ ≤ 1/(16*K^5) + 6*K*(1/(96*K^6)) := by gcongr
    _ = _ := by field_simp; ring

/-- Parity of the original input, not an output-side mask applied after
Fourier extraction. The definition agrees with the ternary lattice split. -/
def part (p : Fin 2) (f : Wave) : Wave := fun z => if z%2 = (p.val:ℤ) then f z else 0

theorem part_derivative (p : Fin 2) (f : Wave) {h : ℤ} (hh : Even h) (z : ℤ) :
    part p (fun a => f (a+h)*star (f a)) z = part p f (z+h) * star (part p f z) := by
  obtain ⟨d, hd⟩ := hh
  have hp : (z+h)%2 = z%2 := by omega
  by_cases hz : z%2=(p.val:ℤ) <;> simp [part, hp, hz]

/-- Instantiation with derivative weights as supplied by a parity-split
ternary physical sum. All three integer gaps, wave choices and signs may
vary with the label in `adaptive_peaks`. -/
def derivativeChart (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (flip : Fin 3 → Bool) (v : Fin 3 → Wave) (h : Fin 3 → ℤ) : Chart where
  a := a; b := b; c := c; ha := ha; hb := hb; hc := hc; hab := hab; hac := hac; hbc := hbc
  flip := flip
  w i p := part p (fun z => v i (z+h i)*star (v i z))

/-- Exact `mean`-normalized true Wigner coefficient on the selected parity
wave. The frequency is `carrier i * u`, and is not chosen separately by leg. -/
theorem derivativeChart_W (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (flip : Fin 3 → Bool) (v : Fin 3 → Wave) (h : Fin 3 → ℤ) (Y : ℕ) (i : Fin 3)
    (p : Fin 2) (u : ℝ) (hh : Even (h i)) :
    let F := derivativeChart a b c ha hb hc hab hac hbc flip v h
    F.W (rootN Y) (rootBox Y) i p u = mean Y (fun z => part p (v i) (z+h i) *
      star (part p (v i) z) * e ((F.carrier i * u) * (z:ℝ))) := by
  intro F
  exact F.W_derivative (fun z _ => part_derivative p (v i) hh z) u

end E773.TrianglePeaks15
