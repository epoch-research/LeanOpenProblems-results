import Submission.IntervalAP
import Submission.SignModuli

/-! Recursive selection of mixed-radix prime factors for a slowly varying family of recipes. -/

open Filter Set
open scoped Topology

namespace Erdos66Template

/-- All factors of one type use a fixed reduced residue class and a fixed buffer.
`admissible` can demand extra finite-field charts, theorems or numerical bounds. -/
structure PrimeRecipe where
  q : ℕ
  a : ℕ
  qpos : 0 < q
  coprime : a.Coprime q
  buffer : ℕ
  buffer_pos : 0 < buffer
  θ : ℝ
  theta_pos : 0 < θ
  admissible : ℕ → Prop
  eventually_admissible : ∀ᶠ p : ℕ in atTop, p.Prime → p ≡ a [MOD q] → admissible p

namespace PrimeRecipe

/-- Each of the two data digits is interleaved with one buffer digit. -/
def modulus (R : PrimeRecipe) (p : ℕ) : ℕ := (p * R.buffer)^2

/-- All conditions on the prime for one factor, given the preceding complete modulus. -/
structure Valid (R : PrimeRecipe) (U p : ℕ) : Prop where
  prime : p.Prime
  congr : p ≡ R.a [MOD R.q]
  adm : R.admissible p
  log_lo : R.θ * Real.log U < Real.log (R.modulus p)
  log_hi : Real.log (R.modulus p) < 2 * R.θ * Real.log U

lemma eventually_select (R : PrimeRecipe) : ∀ᶠ U : ℕ in atTop, ∃ p : ℕ, R.Valid U p := by
  let _ : NeZero R.q := ⟨R.qpos.ne'⟩
  have hau : IsUnit (R.a : ZMod R.q) := (ZMod.isUnit_iff_coprime ..).2 R.coprime
  have hlog : Tendsto (fun U : ℕ ↦ Real.log U) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have pwindow := eventually_prime_log_interval hau
    (show 0 < R.θ/2 by linarith [R.theta_pos]) (show R.θ/2 < 3*R.θ/4 by linarith [R.theta_pos])
  obtain ⟨K,hK⟩ := eventually_atTop.mp R.eventually_admissible
  have hbuf : Tendsto (fun U : ℕ ↦ R.θ / 4 * Real.log U) atTop atTop :=
    hlog.const_mul_atTop (by linarith [R.theta_pos])
  have hprime : Tendsto (fun U : ℕ ↦ R.θ / 2 * Real.log U) atTop atTop :=
    hlog.const_mul_atTop (by linarith [R.theta_pos])
  filter_upwards [hlog.eventually pwindow, hbuf.eventually_gt_atTop (Real.log R.buffer),
    hprime.eventually_gt_atTop (Real.log (K+1))] with U hh Hb HK
  obtain ⟨p,pp,hpa,h₁,h₂⟩ := hh
  have hcongr := (ZMod.natCast_eq_natCast_iff ..).mp hpa
  have hpK : K ≤ p := by
    have hk1 : 0 < (K+1 : ℝ) := by positivity
    have hpk : Real.log (K+1) < Real.log p := HK.trans h₁
    have h := (Real.log_lt_log_iff hk1 (Nat.cast_pos.mpr pp.pos)).mp hpk
    exact_mod_cast ((le_add_of_nonneg_right (show 0≤(1:ℝ) by norm_num)).trans h.le : (K:ℝ) ≤ p)
  have hbpos := R.buffer_pos
  have hmb : Real.log (R.modulus p) = 2*(Real.log p + Real.log R.buffer) := by
    unfold modulus
    push_cast
    rw [Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr pp.ne_zero) (Nat.cast_ne_zero.mpr hbpos.ne')]
    norm_num
  have hbn : 0 ≤ Real.log R.buffer := Real.log_nonneg (by exact_mod_cast hbpos : (1:ℝ) ≤ R.buffer)
  refine ⟨p,pp,hcongr,hK _ hpK pp hcongr, ?_, ?_⟩ <;> rw [hmb]
  · linarith
  · linarith

/-- Within a signed-prime recipe, the admissible primes can also carry any property
that follows, for all sufficiently large primes, from the prescribed sign pattern. -/
theorem exists_signed (k b : ℕ) (bpos : 0 < b) (θ : ℝ) (hθ : 0 < θ) (neg : ℕ → Bool)
    (chart : ℕ → Prop) (hchart : ∀ᶠ p : ℕ in atTop, p.Prime → p % 4 = 1 →
      (∀ i < k, jacobiSym (signSlope k i) p = if neg i then (-1:ℤ) else 1) → chart p) :
    ∃ R : PrimeRecipe, R.buffer = b ∧ R.θ = θ ∧
      ∀ {U p}, R.Valid U p → chart p ∧ p % 4 = 1 ∧
        ∀ i < k, jacobiSym (signSlope k i) p = if neg i then (-1:ℤ) else 1 := by
  obtain ⟨q,a,hq,ha,H⟩ := exists_residue_signed_slopes k neg
  have hadm : ∀ᶠ p : ℕ in atTop, p.Prime → p ≡ a [MOD q] → chart p := by
    filter_upwards [hchart] with p hp hpr hpa
    exact hp hpr (H p hpa).1 (H p hpa).2
  refine ⟨⟨q,a,Nat.pos_of_ne_zero hq,ha,b,bpos,θ,hθ,chart,hadm⟩,rfl,rfl,?_⟩
  intro U p v
  exact ⟨v.adm,H p v.congr⟩

end PrimeRecipe

/-- A sequence of primes realizing all indicated factor types, with explicit prefix products. -/
structure PrimeSchedule (R : ℕ → PrimeRecipe) (U₀ : ℕ) where
  p : ℕ → ℕ
  U : ℕ → ℕ
  U_zero : U 0 = U₀
  U_succ : ∀ t, U (t+1) = U t * (R t).modulus (p t)
  valid : ∀ t, (R t).Valid (U t) (p t)

namespace PrimeSchedule

lemma radix_two_le {r : PrimeRecipe} {u p : ℕ} (v : r.Valid u p) : 2 ≤ r.modulus p := by
  unfold PrimeRecipe.modulus
  have h := v.prime.two_le
  have hab : p ≤ p * r.buffer := Nat.le_mul_of_pos_right _ r.buffer_pos
  nlinarith

variable {R : ℕ → PrimeRecipe} {U₀ : ℕ}

lemma U_eq_prod (S : PrimeSchedule R U₀) (n : ℕ) : S.U n = U₀ * ∏ i ∈ Finset.range n, (R i).modulus (S.p i) := by
  induction n with
  | zero => simpa using S.U_zero
  | succ n ih => rw [S.U_succ, ih, Finset.prod_range_succ, mul_assoc]

lemma U_ge_exp (S : PrimeSchedule R U₀) (n : ℕ) : U₀ * 2^n ≤ S.U n := by
  induction n with
  | zero => simp [S.U_zero]
  | succ n ih => rw [pow_succ, ← mul_assoc, S.U_succ]; exact Nat.mul_le_mul ih (radix_two_le (S.valid n))

lemma U_strictMono (S : PrimeSchedule R U₀) (hU : 0 < U₀) : StrictMono S.U := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [S.U_succ]
  have hU' : 0 < S.U n := (Nat.mul_pos hU (by positivity : 0<2^n)).trans_le (S.U_ge_exp n)
  simpa using Nat.mul_lt_mul_of_pos_left (radix_two_le (S.valid n)) hU'

lemma log_step (S : PrimeSchedule R U₀) (hU : 0 < U₀) (n : ℕ) :
    (1 + (R n).θ) * Real.log (S.U n) < Real.log (S.U (n+1)) ∧
     Real.log (S.U (n+1)) < (1 + 2 * (R n).θ) * Real.log (S.U n) := by
  have Upos : 0 < S.U n := (Nat.mul_pos hU (by positivity : 0<2^n)).trans_le (S.U_ge_exp n)
  have Dpos : 0 < (R n).modulus (S.p n) := by have := radix_two_le (S.valid n); omega
  rw [S.U_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Upos.ne') (Nat.cast_ne_zero.mpr Dpos.ne')]
  constructor
  · linarith [(S.valid n).log_lo]
  · linarith [(S.valid n).log_hi]

private theorem select_iter (R : ℕ → PrimeRecipe) {U₀ : ℕ} (hU : 0 < U₀)
    (hpick : ∀ t u : ℕ, U₀ + t ≤ u → ∃ p : ℕ, (R t).Valid u p) :
    Nonempty (PrimeSchedule R U₀) := by
  classical
  let pick (t u : ℕ) := if h : U₀ + t ≤ u then Classical.choose (hpick t u h) else 2
  have hgood (t u : ℕ) (h : U₀+t ≤ u) : (R t).Valid u (pick t u) := by
    simpa only [pick, dif_pos h] using Classical.choose_spec (hpick t u h)
  let U : ℕ → ℕ := Nat.rec U₀ fun n u ↦ u * (R n).modulus (pick n u)
  have hnext (n) : U (n+1) = U n * (R n).modulus (pick n (U n)) := rfl
  have H (t : ℕ) : U₀ + t ≤ U t := by
    induction t with
    | zero => simp [U]
    | succ t ih =>
      rw [hnext]
      have z : 0 < U t := by omega
      have ht := Nat.mul_lt_mul_of_pos_left (radix_two_le (hgood t (U t) ih)) z
      simp only [mul_one] at ht
      omega
  exact ⟨⟨fun t ↦ pick t (U t), U, rfl, hnext, fun t ↦ hgood t (U t) (H t)⟩⟩

/-- Every sequence of slowly exposed finite factor menus is realized. The cost per stage
can be fixed before choosing its exposure clock or the initial prefix size. -/
theorem exists_cost {I : ℕ → Type*} [∀ j, Finite (I j)] (menu : (j : ℕ) → I j → PrimeRecipe) :
    ∃ cost : ℕ → ℕ, ∀ U₀ : ℕ, 0 < U₀ → ∀ (clock : ℕ → ℕ) (typ : (t : ℕ) → I (clock t)),
      (∀ t, cost (clock t) ≤ U₀ + t) →
      Nonempty (PrimeSchedule (fun t ↦ menu (clock t) (typ t)) U₀) := by
  have H (j : ℕ) : ∃ N : ℕ, ∀ u ≥ N, ∀ i, ∃ p : ℕ, (menu j i).Valid u p :=
    eventually_atTop.mp (eventually_all.mpr fun i ↦ (menu j i).eventually_select)
  choose C hC using H
  refine ⟨C, fun U₀ hU clock typ Ht ↦ select_iter _ hU ?_⟩
  intro t u h
  exact hC _ _ ((Ht t).trans h) (typ t)

end PrimeSchedule

end Erdos66Template
