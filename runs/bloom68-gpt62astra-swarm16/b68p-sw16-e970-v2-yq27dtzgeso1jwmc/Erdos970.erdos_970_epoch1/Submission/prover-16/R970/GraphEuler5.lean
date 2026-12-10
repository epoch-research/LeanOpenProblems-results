import Mathlib

/-!
# Small rational graphs: finite Euler products

For the rational graph `a/b`, the phase `r p` is unaligned at `p` if
`b * r p ≠ a` in `ZMod p`. The signed cofactor is `m`. The relative hit rate
is `1/p` at `p ∣ b`, `1/(p-1)` at the other active primes, and zero at
omitted primes. The ordinary reference product includes **all** unaligned
inner primes, even those omitted because they divide `m`.

This is only the deterministic Euler part of f185 §4. The AP counting step
also requires a unit base class (`m.natAbs.Coprime b`), avoidance of aligned
inner primes, and prime-distribution estimates; those are not Euler inputs.
There are no local imports. `V` and `V'` have the definitional forms of the
ordinary and mixed Euler mains of the finite fundamental lemma.
-/

namespace Erdos970.GraphEuler5
open Finset Filter
noncomputable section

abbrev Phase := (p : ℕ) → ZMod p

abbrev Unaligned (a : ℤ) (b : ℕ) (r : Phase) (p : ℕ) : Prop :=
  (b : ZMod p) * r p ≠ (a : ZMod p)

/-- Absolute value of `b*m`, including for negative cofactors. -/
def bm (b : ℕ) (m : ℤ) : ℕ := b * m.natAbs

@[simp] theorem natAbs_bm (b : ℕ) (m : ℤ) : ((b : ℤ) * m).natAbs = bm b m := by
  simp [Int.natAbs_mul, bm]

@[simp] theorem dvd_bm_iff (p b : ℕ) (m : ℤ) : p ∣ bm b m ↔ (p : ℤ) ∣ (b : ℤ) * m := by
  rw [Int.natCast_dvd, natAbs_bm]

abbrev ActiveAt (a : ℤ) (b : ℕ) (m : ℤ) (r : Phase) (p : ℕ) : Prop :=
  p ∣ b ∨ (¬ p ∣ bm b m ∧ Unaligned a b r p)

def unaligned (a : ℤ) (b : ℕ) (r : Phase) (I : Finset ℕ) : Finset ℕ :=
  I.filter (Unaligned a b r)

def active (a : ℤ) (b : ℕ) (m : ℤ) (r : Phase) (I : Finset ℕ) : Finset ℕ :=
  I.filter (ActiveAt a b m r)

@[simp] theorem mem_unaligned {a : ℤ} {b p : ℕ} {r : Phase} {I : Finset ℕ} :
    p ∈ unaligned a b r I ↔ p ∈ I ∧ Unaligned a b r p := mem_filter

@[simp] theorem mem_active {a m : ℤ} {b p : ℕ} {r : Phase} {I : Finset ℕ} :
    p ∈ active a b m r I ↔ p ∈ I ∧ ActiveAt a b m r p := mem_filter

/-- The sole parity requirement on the Euler side (no unit hit of weight 1). -/
def TwoOK (a : ℤ) (b : ℕ) (m : ℤ) (r : Phase) : Prop :=
  Unaligned a b r 2 → ¬ 2 ∣ b → (2 : ℤ) ∣ m

/-- Relative hit denominator at an **active** prime; values off this set do not matter. -/
def den (b p : ℕ) : ℕ := if p ∣ b then p else p - 1

@[simp] theorem den_of_dvd {b p : ℕ} (h : p ∣ b) : den b p = p := if_pos h
@[simp] theorem den_of_not_dvd {b p : ℕ} (h : ¬ p ∣ b) : den b p = p - 1 := if_neg h

theorem den_cases (b p : ℕ) : den b p = p ∨ den b p = p - 1 := by
  by_cases h : p ∣ b <;> simp [h]

theorem den_le (b p : ℕ) : den b p ≤ p := by rcases den_cases b p with h | h <;> omega

theorem unaligned_of_dvd {a : ℤ} {b p : ℕ} {r : Phase} (ha : a.natAbs.Coprime b)
    (hp : p.Prime) (hd : p ∣ b) : Unaligned a b r p := by
  have hb : (b : ZMod p) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b : ℤ) p).2 (Int.natCast_dvd_natCast.2 hd)
  intro halign
  have hz : (a : ZMod p) = 0 := by simpa [hb] using halign.symm
  exact (hp.coprime_iff_not_dvd.mp (ha.symm.of_dvd_left hd))
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz))

theorem active_subset_unaligned {a m : ℤ} {b : ℕ} {r : Phase} {I : Finset ℕ}
    (ha : a.natAbs.Coprime b) (hI : ∀ p ∈ I, p.Prime) :
    active a b m r I ⊆ unaligned a b r I := by
  intro p hp
  obtain ⟨hi, h | h⟩ := mem_active.mp hp
  · exact mem_unaligned.mpr ⟨hi, unaligned_of_dvd ha (hI p hi) h⟩
  · exact mem_unaligned.mpr ⟨hi, h.2⟩

theorem one_lt_den_of_active {a m : ℤ} {b p : ℕ} {r : Phase} (h₂ : TwoOK a b m r)
    (hp : p.Prime) (hac : ActiveAt a b m r p) : 1 < den b p := by
  by_cases hd : p ∣ b
  · simpa [hd] using hp.one_lt
  obtain ⟨hn, hu⟩ := hac.resolve_left hd
  have hne : p ≠ 2 := by
    rintro rfl
    exact hn (dvd_mul_of_dvd_right (Int.natCast_dvd.mp (h₂ hu hd)) b)
  rw [den_of_not_dvd hd]; have := hp.two_le; omega

/-- Exactly the mixed sieve's `Admissible` premise, without importing it. -/
theorem active_admissible {a m : ℤ} {b : ℕ} {r : Phase} {I : Finset ℕ}
    (h₂ : TwoOK a b m r) (hI : ∀ p ∈ I, p.Prime) :
    ∀ p ∈ active a b m r I, 1 < den b p ∧ (den b p = p ∨ den b p = p - 1) := by
  intro p hp
  obtain ⟨hi, h⟩ := mem_active.mp hp
  exact ⟨one_lt_den_of_active h₂ (hI p hi) h, den_cases ..⟩

/-- Ordinary finite survival product. -/
def V (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))

/-- Relative survival product, evaluated only on the active coordinates. -/
def V' (b : ℕ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 1 / (den b p : ℝ))

private theorem factor_pos {n : ℕ} (h : 1 < n) : 0 < 1 - 1 / (n : ℝ) := by
  have h' : (1 : ℝ) < n := by exact_mod_cast h
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h')).mpr h')

theorem V_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < V S :=
  prod_pos fun p hp => factor_pos (hS p hp).one_lt

theorem V'_pos {b : ℕ} {S : Finset ℕ} (hd : ∀ p ∈ S, 1 < den b p) : 0 < V' b S :=
  prod_pos fun p hp => factor_pos (hd p hp)

theorem V_antitone {A S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hAS : A ⊆ S) : V S ≤ V A :=
  prod_le_prod_of_subset_of_le_one hAS (fun p hp => (factor_pos (hS p hp).one_lt).le)
    (fun p _ _ => sub_le_self _ (by positivity))

/-- Ratio of the mixed to ordinary local factors for `p ∤ b`, `3 ≤ p`. -/
def correction (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)^2

/-- Exact telescope over `n = p-1` in `[2,N+1]`, including the empty product. -/
theorem prod_correction_Icc (N : ℕ) :
    ∏ p ∈ Icc 3 (N + 2), correction p = ((N : ℝ) + 2) / (2 * (N + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show N + 1 + 2 = (N + 2) + 1 by omega, prod_Icc_succ_top (by omega), ih]
    simp only [correction, Nat.cast_succ, add_sub_cancel_right]
    field_simp; ring

/-- Uniform lower bound for *any subset*, without using prime asymptotics. -/
theorem half_le_prod_correction {S : Finset ℕ} (hS : ∀ p ∈ S, 3 ≤ p) :
    1 / 2 ≤ ∏ p ∈ S, correction p := by
  let N := S.sup id
  have hsub : S ⊆ Icc 3 (N + 2) := by
    intro p hp
    have h : p ≤ N := le_sup (f := id) hp
    exact mem_Icc.mpr ⟨hS p hp, by omega⟩
  calc (1 : ℝ)/2 ≤ ((N : ℝ) + 2) / (2 * (N + 1)) := by
         rw [le_div_iff₀ (by positivity)]; linarith
    _ = _ := (prod_correction_Icc N).symm
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_le_one hsub
      · intro p hp
        have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
        apply sub_nonneg.mpr ((div_le_one (pow_pos (by linarith : 0 < (p : ℝ) - 1) 2)).mpr _)
        nlinarith
      · intro p _ _; exact sub_le_self _ (by positivity)

theorem V'_factorization {b : ℕ} {S : Finset ℕ} (hd : ∀ p ∈ S, 1 < den b p) :
    V' b S = V S * ∏ p ∈ S with ¬ p ∣ b, correction p := by
  rw [V', V, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : p ∣ b
  · simp [h]
  · have hden := hd p hp
    rw [den_of_not_dvd h] at hden
    have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    simp only [den_of_not_dvd h, h, not_false_eq_true, if_true, correction,
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    field_simp [ne_of_gt (zero_lt_one.trans hp'), ne_of_gt (sub_pos.mpr hp')]; ring

theorem half_V_le_V' {b : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hd : ∀ p ∈ S, 1 < den b p) : V S / 2 ≤ V' b S := by
  have h := half_le_prod_correction (S := S.filter fun p => ¬ p ∣ b) (by
    intro p hp; obtain ⟨hi, hn⟩ := mem_filter.mp hp
    have := hd p hi; rw [den_of_not_dvd hn] at this; omega)
  simpa only [V'_factorization hd, ← div_eq_mul_one_div] using
    mul_le_mul_of_nonneg_left h (V_pos hS).le

/-- Dropping coordinates (e.g. divisors of `m`) cannot hurt the lower bound. -/
theorem half_V_le_V'_of_subset {b : ℕ} {A S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hAS : A ⊆ S) (hd : ∀ p ∈ A, 1 < den b p) : V S / 2 ≤ V' b A :=
  (div_le_div_of_nonneg_right (V_antitone hS hAS) (by norm_num)).trans
    (half_V_le_V' (fun p hp => hS p (hAS hp)) hd)

/-- f185 §4 inner comparison against the full unaligned part, not the active part. -/
theorem inner_survival {a m : ℤ} {b : ℕ} {r : Phase} {I : Finset ℕ}
    (ha : a.natAbs.Coprime b) (h₂ : TwoOK a b m r) (hI : ∀ p ∈ I, p.Prime) :
    V (unaligned a b r I) / 2 ≤ V' b (active a b m r I) :=
  half_V_le_V'_of_subset (fun p hp => hI p (mem_unaligned.mp hp).1)
    (active_subset_unaligned ha hI) (fun p hp => (active_admissible h₂ hI p hp).1)

/-- Ordinary reciprocal mass of a finite set of prime labels. -/
def mass (E : Finset ℕ) : ℝ := ∑ p ∈ E, 1 / (p : ℝ)

/-- All divisors of `b|m|` among the marks are discarded, even those dividing `b`. -/
def deleted (b : ℕ) (m : ℤ) (E : Finset ℕ) := E.filter fun p => p ∣ bm b m

def remaining (b : ℕ) (m : ℤ) (E : Finset ℕ) := E.filter fun p => ¬ p ∣ bm b m

@[simp] theorem mem_remaining {b p : ℕ} {m : ℤ} {E : Finset ℕ} :
    p ∈ remaining b m E ↔ p ∈ E ∧ ¬ p ∣ bm b m := mem_filter

theorem mass_deleted_add_remaining (b : ℕ) (m : ℤ) (E : Finset ℕ) :
    mass (deleted b m E) + mass (remaining b m E) = mass E :=
  sum_filter_add_sum_filter_not _ _ _

theorem den_on_remaining {b p : ℕ} {m : ℤ} {E : Finset ℕ} (hp : p ∈ remaining b m E) :
    den b p = p - 1 :=
  den_of_not_dvd fun h => (mem_remaining.mp hp).2 (dvd_mul_of_dvd_left h m.natAbs)

/-- Finite log-product bound: distinct prime divisors have product at most `n`.
Only the primes actually dividing `n` need be bounded below by `x`. -/
theorem mass_filter_dvd_le_log {n : ℕ} (hn : 0 < n) {E : Finset ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hE : ∀ p ∈ E, p.Prime) (hlo : ∀ p ∈ E, p ∣ n → x ≤ (p : ℝ)) :
    mass (E.filter (· ∣ n)) ≤ Real.log n / (x * Real.log x) := by
  let F := E.filter (· ∣ n)
  have hpos (p : ℕ) (hp : p ∈ F) : 0 < (p : ℝ) := by
    exact_mod_cast (hE p (mem_filter.mp hp).1).pos
  have hd : (∏ p ∈ F, p) ∣ n := prod_primes_dvd n
    (fun p hp => (hE p (mem_filter.mp hp).1).prime) (fun _ hp => (mem_filter.mp hp).2)
  have hprod : ∏ p ∈ F, (p : ℝ) ≤ n := by
    rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hn hd
  have hx₀ : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  apply (le_div_iff₀ (mul_pos hx₀ hlog)).mpr
  change (∑ p ∈ F, 1 / (p : ℝ)) * _ ≤ _
  rw [sum_mul]
  calc ∑ p ∈ F, 1 / (p : ℝ) * (x * Real.log x) ≤ ∑ p ∈ F, Real.log p := by
         apply sum_le_sum; intro p hp
         obtain ⟨hi, hd⟩ := mem_filter.mp hp
         have hxp := hlo p hi hd
         calc 1 / (p : ℝ) * (x * Real.log x) = (x / p) * Real.log x := by ring
           _ ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right ((div_le_one (hpos p hp)).mpr hxp) hlog.le
           _ ≤ Real.log p := by simpa using Real.log_le_log hx₀ hxp
    _ = Real.log (∏ p ∈ F, (p : ℝ)) := (Real.log_prod (fun p hp => (hpos p hp).ne')).symm
    _ ≤ Real.log n := Real.log_le_log (prod_pos hpos) hprod

theorem bm_pos {b : ℕ} {m : ℤ} (hb : 0 < b) (hm : m ≠ 0) : 0 < bm b m :=
  Nat.mul_pos hb (Int.natAbs_pos.mpr hm)

theorem cast_bm (b : ℕ) (m : ℤ) : (bm b m : ℝ) = |(b : ℝ) * (m : ℝ)| := by
  simp [bm, Nat.cast_natAbs, abs_mul]

/-- Signed-cofactor version of the finite deletion inequality. -/
theorem deleted_mass_le_log {b : ℕ} {m : ℤ} (hb : 0 < b) (hm : m ≠ 0) {E : Finset ℕ}
    {x : ℝ} (hx : 2 ≤ x) (hE : ∀ p ∈ E, p.Prime) (hlo : ∀ p ∈ E, x ≤ (p : ℝ)) :
    mass (deleted b m E) ≤ Real.log (bm b m : ℝ) / (x * Real.log x) :=
  mass_filter_dvd_le_log (bm_pos hb hm) hx hE (fun p hp _ => hlo p hp)

/-- The half-open mark window in f185. Only the lower endpoint enters the cost. -/
abbrev InMarkWindow (Q : ℝ) (p : ℕ) : Prop :=
  Q ^ (3/8 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Q ^ (2/5 : ℝ)

/-- Quantitative `O_J(Q^(-3/8))` discarded mass under the polynomial height bound. -/
theorem deleted_mass_le_window (J : ℕ) {Q : ℝ} (hQ : 1 < Q) (hx : 2 ≤ Q^(3/8 : ℝ))
    {b : ℕ} {m : ℤ} (hb : 0 < b) (hm : m ≠ 0) (hsize : (bm b m : ℝ) ≤ Q^(2*J+2))
    {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime) (hlo : ∀ p ∈ E, Q^(3/8 : ℝ) ≤ (p : ℝ)) :
    mass (deleted b m E) ≤ ((8/3 : ℝ) * (2*(J : ℝ)+2)) / Q^(3/8 : ℝ) := by
  have hlog := Real.log_le_log (by exact_mod_cast bm_pos hb hm) hsize
  rw [Real.log_pow] at hlog
  have hQ₀ := zero_lt_one.trans hQ
  have hlogQ := Real.log_pos hQ
  have hx₀ := Real.rpow_pos_of_pos hQ₀ (3/8 : ℝ)
  calc mass (deleted b m E) ≤ _ := deleted_mass_le_log hb hm hx hE hlo
    _ ≤ (((2*J+2 : ℕ) : ℝ) * Real.log Q) / (Q^(3/8 : ℝ) * Real.log (Q^(3/8 : ℝ))) :=
      div_le_div_of_nonneg_right hlog (mul_nonneg hx₀.le (Real.log_nonneg (by linarith)))
    _ = _ := by
      rw [Real.log_rpow hQ₀]; push_cast; field_simp

/-- Uniform small-o in epsilon form. The threshold is independent of `a,b,m,r,E`. -/
theorem eventually_deleted_mass_le (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {b : ℕ} {m : ℤ}, 0 < b → m ≠ 0 →
      (bm b m : ℝ) ≤ Q^(2*J+2) → ∀ {E : Finset ℕ}, (∀ p ∈ E, p.Prime) →
      (∀ p ∈ E, Q^(3/8 : ℝ) ≤ (p : ℝ)) → mass (deleted b m E) ≤ δ := by
  let K : ℝ := 8/3 * (2*(J : ℝ)+2)
  have ht := tendsto_rpow_atTop (by norm_num : 0 < (3/8 : ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually_ge_atTop 2,
    ht.eventually_ge_atTop (K / δ)] with Q hQ hx hK
  intro b m hb hm hsize E hE hlo
  refine (deleted_mass_le_window J hQ hx hb hm hsize hE hlo).trans ?_
  change K / Q^(3/8 : ℝ) ≤ δ
  apply (div_le_iff₀ (show 0 < Q^(3/8 : ℝ) by linarith)).mpr
  exact (div_le_iff₀ hδ).mp hK |>.trans_eq (mul_comm _ _)

/-- f185's original unaligned mass `τ/3` leaves at least `τ/4`; this does not
assume a distribution theorem for the marks. -/
theorem eventually_remaining_mass_quarter (J : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {b : ℕ} {m : ℤ}, 0 < b → m ≠ 0 →
      (bm b m : ℝ) ≤ Q^(2*J+2) → ∀ {E : Finset ℕ}, (∀ p ∈ E, p.Prime) →
      (∀ p ∈ E, InMarkWindow Q p) → τ/3 ≤ mass E → τ/4 ≤ mass (remaining b m E) := by
  filter_upwards [eventually_deleted_mass_le J (show 0 < τ/12 by positivity)] with Q hQ
  intro b m hb hm hsize E hE hw hmass
  have hdel := hQ hb hm hsize hE (fun p hp => (hw p hp).1.le)
  linarith only [hdel, mass_deleted_add_remaining b m E, hmass]

/-- The *same* denominator is admissible on the union, including the remaining marks. -/
theorem active_remaining_admissible {a m : ℤ} {b : ℕ} {r : Phase} {I E : Finset ℕ}
    (h₂ : TwoOK a b m r) (hI : ∀ p ∈ I, p.Prime) (hE : ∀ p ∈ E, p.Prime)
    (hu : ∀ p ∈ E, Unaligned a b r p) :
    ∀ p ∈ active a b m r I ∪ remaining b m E,
      1 < den b p ∧ (den b p = p ∨ den b p = p - 1) := by
  intro p hp
  rcases mem_union.mp hp with hi | he
  · exact active_admissible h₂ hI p hi
  obtain ⟨he, hn⟩ := mem_remaining.mp he
  exact ⟨one_lt_den_of_active h₂ (hE p he) (Or.inr ⟨hn, hu p he⟩), den_cases ..⟩

/-- A mixed denominator is at most `p`, so ordinary reciprocal mass suffices
in the exponential upper bound; no independence between different sums is used. -/
theorem V'_le_exp_neg_mass {b : ℕ} {S : Finset ℕ} (hd : ∀ p ∈ S, 1 < den b p) :
    V' b S ≤ Real.exp (-mass S) := by
  rw [mass, ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod (fun p hp => (factor_pos (hd p hp)).le)
  intro p hp
  have hpos : 0 < (den b p : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (hd p hp))
  have hrec := one_div_le_one_div_of_le hpos (show (den b p : ℝ) ≤ p by exact_mod_cast den_le b p)
  calc 1 - 1 / (den b p : ℝ) ≤ 1 - 1 / (p : ℝ) := sub_le_sub_left hrec _
    _ ≤ Real.exp (-(1 / (p : ℝ))) := by simpa [sub_eq_add_neg, add_comm] using
                                            Real.add_one_le_exp (-(1 / (p : ℝ)))

/-- Only *fresh* marks drop the Euler product. This version allows overlap. -/
theorem V'_union_le_exp {b : ℕ} {F E : Finset ℕ} (hd : ∀ p ∈ F ∪ E, 1 < den b p) :
    V' b (F ∪ E) ≤ V' b F * Real.exp (-mass (E \ F)) := by
  calc V' b (F ∪ E) = V' b (F ∪ (E \ F)) := congrArg _ union_sdiff_self_eq_union.symm
    _ = V' b F * V' b (E \ F) := prod_union disjoint_sdiff
    _ ≤ _ := mul_le_mul_of_nonneg_left (V'_le_exp_neg_mass fun p hp =>
      hd p (mem_union_right _ (mem_sdiff.mp hp).1))
      (V'_pos fun p hp => hd p (mem_union_left _ hp)).le

/-- Explicit relative Euler margin before choosing the tolerance. -/
theorem marked_margin_exp {b : ℕ} {F E : Finset ℕ} {τ ε : ℝ}
    (hd : ∀ p ∈ F ∪ E, 1 < den b p) (hmass : τ ≤ mass (E \ F)) (hε : 0 ≤ ε) :
    ((1 - ε) - (1 + ε) * Real.exp (-τ)) * V' b F ≤
      (1 - ε) * V' b F - (1 + ε) * V' b (F ∪ E) := by
  have hF := (V'_pos fun p hp => hd p (mem_union_left _ hp)).le
  have h := (V'_union_le_exp hd).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hmass)) hF)
  linarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 + ε)]

/-- A tolerance and final absolute constant for a fixed lower mass `τ > 0`. -/
def tolerance (τ : ℝ) : ℝ := (1 - Real.exp (-τ)) / 4

theorem tolerance_pos {τ : ℝ} (hτ : 0 < τ) : 0 < tolerance τ :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ))) (by norm_num)

private theorem margin_coeff {ε τ : ℝ} (hτ : 0 < τ) (hε₀ : 0 ≤ ε) (hε : ε ≤ tolerance τ) :
    2 * tolerance τ ≤ (1 - ε) - (1 + ε) * Real.exp (-τ) := by
  have h := mul_le_of_le_one_right hε₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ.le))
  unfold tolerance at *; linarith only [h, hε]

/-- Sieve-ready margin against the ordinary reference `S`. The active inner set
`F` can be a strict subset of `S`. For overlapping marks, require mass on `E \ F`. -/
theorem marked_margin {b : ℕ} {S F E : Finset ℕ} {τ ε : ℝ} (hτ : 0 < τ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ tolerance τ) (hS : ∀ p ∈ S, p.Prime) (hFS : F ⊆ S)
    (hd : ∀ p ∈ F ∪ E, 1 < den b p) (hmass : τ ≤ mass (E \ F)) :
    tolerance τ * V S ≤ (1 - ε) * V' b F - (1 + ε) * V' b (F ∪ E) := by
  have hdF (p : ℕ) (hp : p ∈ F) := hd p (mem_union_left _ hp)
  have hlo := half_V_le_V'_of_subset hS hFS hdF
  calc tolerance τ * V S ≤ (2 * tolerance τ) * V' b F := by
         linarith only [mul_le_mul_of_nonneg_left hlo (tolerance_pos hτ).le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (margin_coeff hτ hε₀ hε) (V'_pos hdF).le
    _ ≤ _ := marked_margin_exp hd hmass hε₀

/-- Small rational graph, unaligned-mark branch, with pre-verified remaining mass. -/
theorem graph_marked_margin {a m : ℤ} {b : ℕ} {r : Phase} {I E : Finset ℕ} {τ ε : ℝ}
    (ha : a.natAbs.Coprime b) (h₂ : TwoOK a b m r) (hI : ∀ p ∈ I, p.Prime)
    (hE : ∀ p ∈ E, p.Prime) (hu : ∀ p ∈ E, Unaligned a b r p) (hsep : Disjoint I E)
    (hτ : 0 < τ) (hmass : τ ≤ mass (remaining b m E)) (hε₀ : 0 ≤ ε) (hε : ε ≤ tolerance τ) :
    tolerance τ * V (unaligned a b r I) ≤ (1 - ε) * V' b (active a b m r I) -
      (1 + ε) * V' b (active a b m r I ∪ remaining b m E) := by
  apply marked_margin hτ hε₀ hε (fun p hp => hI p (mem_unaligned.mp hp).1)
    (active_subset_unaligned ha hI) (fun p hp => (active_remaining_admissible h₂ hI hE hu p hp).1)
  have hdis : Disjoint (active a b m r I) (remaining b m E) :=
    hsep.mono (filter_subset ..) (filter_subset ..)
  rwa [sdiff_eq_self_of_disjoint hdis.symm]

/-- Above `256`, the f185 inner bound `Z=(2Q)^(1/3)` is below the *open* mark band. -/
theorem inner_le_mark_cutoff {Q : ℝ} (hQ : 256 ≤ Q) : (2*Q)^(1/3 : ℝ) ≤ Q^(3/8 : ℝ) := by
  have hQ₀ : 0 < Q := by linarith
  have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^8) (show (2 : ℝ)^8 ≤ Q by norm_num; exact hQ)
  rw [Real.log_pow] at hlog
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hQ₀ _),
    Real.log_rpow (by positivity), Real.log_rpow hQ₀, Real.log_mul (by norm_num) hQ₀.ne']
  norm_num at hlog; linarith

def tau185 : ℝ := Real.log (16/15 : ℝ)

theorem tau185_pos : 0 < tau185 := Real.log_pos (by norm_num)

/-- Even `ε = c = 0.001` works for the surviving mass `log(16/15)/4`. -/
theorem f185_tolerance : 1/1000 ≤ tolerance (tau185 / 4) := by
  have ht : 1/16 ≤ tau185 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (16/15 : ℝ))
    norm_num at this; exact this
  have hexp : 65/64 ≤ Real.exp (tau185/4) := by linarith only [ht, Real.add_one_le_exp (tau185/4)]
  have hinv := (inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (65/64 : ℝ))).mpr hexp
  rw [tolerance, Real.exp_neg]; norm_num at hinv; linarith only [hinv]

/-- End-to-end f185 Euler input. A single threshold in `Q` works for *all*
graphs/cofactors and both prime sets of the indicated heights. The `1/1000`
constants are independent even of `J`. No coprimality assumption on `m` or
avoidance of aligned primes is needed for this deterministic inequality. -/
theorem eventually_f185_margin (J : ℕ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {a m : ℤ} {b : ℕ} {r : Phase} {I E : Finset ℕ},
      0 < b → m ≠ 0 → a.natAbs.Coprime b → TwoOK a b m r → (bm b m : ℝ) ≤ Q^(2*J+2) →
      (∀ p ∈ I, p.Prime ∧ (p : ℝ) ≤ (2*Q)^(1/3 : ℝ)) →
      (∀ p ∈ E, p.Prime ∧ InMarkWindow Q p ∧ Unaligned a b r p) → tau185/3 ≤ mass E →
      (1/1000 : ℝ) * V (unaligned a b r I) ≤
        (1 - 1/1000) * V' b (active a b m r I) -
        (1 + 1/1000) * V' b (active a b m r I ∪ remaining b m E) := by
  filter_upwards [eventually_remaining_mass_quarter J tau185_pos, eventually_ge_atTop (256 : ℝ)]
    with Q hremain hQ
  intro a m b r I E hb hm ha h₂ hsize hI hE hmE
  have hI' := fun p hp => (hI p hp).1
  have hE' := fun p hp => (hE p hp).1
  have hsep : Disjoint I E := disjoint_left.mpr fun _ hi he =>
    (hE _ he).2.1.1.not_ge ((hI _ hi).2.trans (inner_le_mark_cutoff hQ))
  have hmass := hremain hb hm hsize hE' (fun p hp => (hE p hp).2.1) hmE
  exact (mul_le_mul_of_nonneg_right f185_tolerance
    (V_pos fun p hp => hI' p (mem_unaligned.mp hp).1).le).trans
    (graph_marked_margin ha h₂ hI' hE' (fun p hp => (hE p hp).2.2) hsep
      (div_pos tau185_pos (by norm_num)) hmass (by norm_num) f185_tolerance)

end
end Erdos970.GraphEuler5
