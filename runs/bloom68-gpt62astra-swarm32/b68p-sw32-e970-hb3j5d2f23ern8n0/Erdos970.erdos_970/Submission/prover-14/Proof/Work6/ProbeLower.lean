import Submission.Proof.Work6.LocalSieve

/-! # Small-level and prime-weight adapters for a sifted interval

These bounds are uniform over the finite families: neither the effective level nor the fraction
of the distribution main that survives is allowed to depend on the residue system. Only the
onset can depend on the fixed exponents and absolute comparison constants.
-/

namespace LocalBrun6
open Finset Filter

/-- A convenient coefficient-level estimate for use with a positive-power distribution theorem. -/
theorem eventually_localLevel_le {a b : ℝ} (ha : 0 < a) (hab : 14000 * a < b) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, (y : ℝ) ≤ (X : ℝ)^a →
      (localLevel y : ℝ) ≤ (X : ℝ)^b := by
  have h := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), h.eventually_ge_atTop 2,
    hh.eventually_ge_atTop ((16:ℝ)^7000)] with X hX hY hK y hy
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hX
  change 2 ≤ (X:ℝ)^a at hY
  change (16:ℝ)^7000 ≤ (X:ℝ)^(b - 14000*a) at hK
  have hsize : (y:ℝ)+2 ≤ 2*(X:ℝ)^a := by linarith only [hy,hY]
  calc
    (localLevel y:ℝ) = (4*((y:ℝ)+2)^2)^7000 := by norm_num only [localLevel, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ (4*(2*(X:ℝ)^a)^2)^7000 := by gcongr
    _ = 16^7000 * (X:ℝ)^(14000*a) := by
      have hn : (X:ℝ)^(a*2) = ((X:ℝ)^a)^2 := by
        simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hX'.le a 2
      rw [show (14000:ℝ)*a = (a * 2) * (7000:ℕ) by push_cast; ring,
        Real.rpow_mul_natCast hX'.le, hn]
      rw [←mul_pow]; congr 1; ring
    _ ≤ (X:ℝ)^(b-14000*a) * (X:ℝ)^(14000*a) :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hX'.le _)
    _ = (X:ℝ)^b := by rw [←Real.rpow_add hX', sub_add_cancel]

/-- In particular `a = 10⁻⁷` gives a level below `X^(1/100)` even with the elementary
constants in `localLevel`. All primes above the floor lie strictly above the real cutoff. -/
theorem eventually_small_cut {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/10000000) :
    ∀ᶠ X : ℕ in atTop,
      2 ≤ ⌊(X:ℝ)^a⌋₊ ∧
      (localLevel ⌊(X:ℝ)^a⌋₊ : ℝ) ≤ (X:ℝ)^(1/100:ℝ) ∧
      (∀ p : ℕ, ⌊(X:ℝ)^a⌋₊ < p → (X:ℝ)^a < p) := by
  have h := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 2,
    eventually_localLevel_le (b := 1/100) ha (by linarith)] with X hge hD
  have hx := Real.rpow_nonneg (Nat.cast_nonneg X : 0 ≤ (X:ℝ)) a
  refine ⟨Nat.le_floor (by simpa using hge), hD _ (Nat.floor_le hx), fun p hp => ?_⟩
  exact (Nat.floor_lt hx).1 hp

/-- The floor loses at most a factor of two in the logarithm of the sieving cutoff. -/
lemma eventually_floor_log_cut (a : ℝ) (ha : 0 < a) : ∀ᶠ X : ℕ in atTop,
    a/2 * Real.log X ≤ Real.log (⌊(X:ℝ)^a⌋₊ : ℕ) ∧
    Real.log (⌊(X:ℝ)^a⌋₊ : ℕ) ≤ a * Real.log X := by
  have h := (tendsto_rpow_atTop (half_pos ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 2, eventually_ge_atTop (1:ℕ)] with X hR hX
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hX
  let R := (X:ℝ)^(a/2)
  change 2 ≤ R at hR
  have he : (X:ℝ)^a = R^2 := by
    dsimp [R]
    simpa using Real.rpow_mul_natCast hX'.le (a/2) 2
  have hfloor := Nat.lt_floor_add_one ((X:ℝ)^a)
  have hle : R ≤ (⌊(X:ℝ)^a⌋₊:ℕ) := by nlinarith only [hfloor, he, hR, sq_nonneg (R-1)]
  have hRpos : 0 < R := by linarith
  constructor
  · simpa only [R,Real.log_rpow hX'] using Real.log_le_log hRpos hle
  · simpa only [Real.log_rpow hX'] using Real.log_le_log (hRpos.trans_le hle)
      (Nat.floor_le (Real.rpow_nonneg hX'.le a))

/-- `log t` is bounded by `2 log X` throughout a probe interval of polylogarithmically enlarged
height. The constant two is independent of the height exponent. -/
lemma eventually_log_weight (B : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ t : ℕ,
    (t : ℝ) ≤ (X:ℝ)*(Real.log X)^B → Real.log t ≤ 2*Real.log X := by
  have h := (isLittleO_log_rpow_rpow_atTop B (s := 1) one_pos).bound one_pos
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with X hX hB t ht
  have h₁ : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hL := Real.log_nonneg h₁
  have hx := (Nat.cast_nonneg X : 0 ≤ (X:ℝ))
  have hB' : (Real.log X)^B ≤ (X:ℝ) := by
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hx,
      abs_of_nonneg (Real.rpow_nonneg hL B)] using hB
  by_cases hzero : t = 0
  · simp [hzero,hL]
  have ht' : 0 < (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have htX : (t:ℝ) ≤ (X:ℝ)^2 := by
    rw [sq]; exact ht.trans (mul_le_mul_of_nonneg_left hB' hx)
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log ht' htX

/-- The sum of theta-errors at strength `X/log(X)^2` is less than a quarter of the sifted
main. The numerator constants in the two lower bounds must be fixed before the limit. -/
lemma eventually_absorb_theta {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    ∀ᶠ X : ℕ in atTop, ∀ m V : ℝ, c*(X:ℝ) ≤ m → v/Real.log X ≤ V →
      (X:ℝ)/Real.log X^2 ≤ m*V/4 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 1, h.eventually_ge_atTop (4/(c*v))] with X h₁ h₂ m V hm hV
  change 1 ≤ Real.log X at h₁
  change 4/(c*v) ≤ Real.log X at h₂
  have hL : 0 < Real.log X := by linarith
  have hK : 1 ≤ (c*v*Real.log X)/4 := by
    have hh := (div_le_iff₀ (mul_pos hc hv)).mp h₂
    linarith only [hh]
  calc
    _ ≤ (X:ℝ)/Real.log X^2 * ((c*v*Real.log X)/4) :=
      le_mul_of_one_le_right (by positivity) hK
    _ = (c*(X:ℝ)) * (v/Real.log X)/4 := by field_simp
    _ ≤ m*V/4 := by gcongr; exact (mul_nonneg hc.le (Nat.cast_nonneg X)).trans hm

/-- One only has to identify rows up to the level of distribution `D`. Beyond it, extending
the error by the sum of all (finitely many) individual discrepancies costs nothing. -/
lemma local_sieve_upto {α : Type*} (T : Finset α) (w : α → ℝ) (H : α → Finset ℕ)
    (S : Finset ℕ) (g err : ℕ → ℝ) (m : ℝ) (z D : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hz : ∀ p ∈ S, p ≤ z) (hw : ∀ t ∈ T, 0 ≤ w t) (hm : 0 ≤ m)
    (hg : ∀ p ∈ S, 0 ≤ g p) (hg' : ∀ p ∈ S, g p ≤ 3/4) (hdim : ∀ p ∈ S, g p ≤ 4/(p : ℝ))
    (he : ∀ d, 0 ≤ err d) (hD : localLevel z ≤ D)
    (hrows : ∀ J ⊆ S, modProd J ≤ D → |count T w H ∅ J - m * mass g J| ≤ err (modProd J)) :
    |count T w H S ∅ - m * volume g S| ≤ m * volume g S / 2 + ∑ d ∈ Icc 1 D, err d := by
  classical
  let E := ∑ J ∈ S.powerset, |count T w H ∅ J - m * mass g J|
  let err' (d : ℕ) : ℝ := if d ≤ D then err d else E
  have he' (d : ℕ) : 0 ≤ err' d := by
    by_cases h : d ≤ D
    · simpa [err',h] using he d
    · simp only [err', if_neg h, E]; exact sum_nonneg (fun _ _ => abs_nonneg _)
  have hr' (J) (hJ : J ⊆ S) : |count T w H ∅ J - m * mass g J| ≤ err' (modProd J) := by
    by_cases h : modProd J ≤ D
    · simpa [err',h] using hrows J hJ h
    · simpa [err',h,E] using single_le_sum
        (f := fun J => |count T w H ∅ J - m * mass g J|)
        (fun _ _ => abs_nonneg _) (mem_powerset.mpr hJ)
  apply (local_sieve T w H S g err' m z hp hz hw hm hg hg' hdim he' hr').trans
  gcongr
  calc
    _ = ∑ d ∈ Icc 1 (localLevel z), err d := sum_congr rfl fun d hd => if_pos ((mem_Icc.mp hd).2.trans hD)
    _ ≤ ∑ d ∈ Icc 1 D, err d := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hD)
      (fun d _ _ => he d)

/-- Use the summed error at the distribution level. In particular no bound for the maximum
of the pointwise AP discrepancies is needed. -/
lemma eventually_lower_of_rows {c v : ℝ} (hc : 0 < c) (hv : 0 < v) {α : Type*} :
    ∀ᶠ X : ℕ in atTop, ∀ (T : Finset α) (w : α → ℝ) (H : α → Finset ℕ)
      (S : Finset ℕ) (g err : ℕ → ℝ) (m : ℝ) (z D : ℕ),
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ≤ z) → (∀ t ∈ T, 0 ≤ w t) →
      (∀ p ∈ S, 0 ≤ g p) → (∀ p ∈ S, g p ≤ 3/4) → (∀ p ∈ S, g p ≤ 4/(p : ℝ)) →
      (∀ d, 0 ≤ err d) →
      (∀ J ⊆ S, modProd J ≤ D → |count T w H ∅ J - m * mass g J| ≤ err (modProd J)) →
      c*(X:ℝ) ≤ m → v/Real.log X ≤ volume g S →
      localLevel z ≤ D → (∑ d ∈ Icc 1 D, err d) ≤ (X:ℝ)/Real.log X^2 →
      m*volume g S/4 ≤ count T w H S ∅ := by
  filter_upwards [eventually_absorb_theta hc hv] with X habs T w H S g err m z D
    hp hz hw hg hg' hdim he hrows hm hV hD hsum
  have hm' := (mul_nonneg hc.le (Nat.cast_nonneg X)).trans hm
  have hcounts := local_sieve_upto T w H S g err m z D hp hz hw hm' hg hg' hdim he hD hrows
  linarith only [(abs_le.mp hcounts).1, hsum, habs m _ hm hV]

/-- The sifted set relevant to a nonnegative weighted prime test: it is legitimate to ignore
all zero-weight positions (in particular composite, non-probe integers). -/
noncomputable def support {α : Type*} (T : Finset α) (w : α → ℝ) (H : α → Finset ℕ)
    (S : Finset ℕ) : Finset α := by classical exact T.filter fun t => Disjoint S (H t) ∧ 0 < w t

@[simp] lemma mem_support {α : Type*} {T : Finset α} {w : α → ℝ} {H : α → Finset ℕ}
    {S : Finset ℕ} {t : α} : t ∈ support T w H S ↔ t ∈ T ∧ Disjoint S (H t) ∧ 0 < w t := by
  classical
  simp [support]

/-- Exact removal of the zero weights in a sifted count. -/
lemma count_eq_sum_support {α : Type*} (T : Finset α) (w : α → ℝ) (H : α → Finset ℕ)
    (S : Finset ℕ) (hw : ∀ t ∈ T, 0 ≤ w t) :
    count T w H S ∅ = ∑ t ∈ support T w H S, w t := by
  classical
  simp only [count, empty_subset, and_true, support, sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases h : 0 < w t
  · simp [h]
  · simp [le_antisymm (not_lt.mp h) (hw t ht)]

/-- Convert a weighted lower bound to a cardinal lower bound without counting composites. -/
lemma le_card_support {α : Type*} (T : Finset α) (w : α → ℝ) (H : α → Finset ℕ)
    (S : Finset ℕ) {W M : ℝ} (hW : 0 < W) (hw : ∀ t ∈ T, 0 ≤ w t)
    (hs : ∀ t ∈ support T w H S, w t ≤ W) (hlo : M ≤ count T w H S ∅) :
    M/W ≤ (support T w H S).card := by
  rw [div_le_iff₀ hW]
  rw [count_eq_sum_support T w H S hw] at hlo
  exact hlo.trans ((sum_le_sum hs).trans_eq (by simp))

end LocalBrun6
