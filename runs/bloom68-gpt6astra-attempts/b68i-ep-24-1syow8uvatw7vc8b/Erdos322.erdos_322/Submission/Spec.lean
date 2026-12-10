import FormalConjecturesUtil

/-!
# Erdős Problem 322

*References:*
- [erdosproblems.com/322](https://www.erdosproblems.com/322)
- [Er36] Erdős, Paul, *On the Representation of an Integer as the Sum of k k-th Powers*. J. London
  Math. Soc. (1936), 133-136.
- [Er65b] Erdős, Paul, *Some recent advances and current problems in number theory*. Lectures on
  Modern Mathematics, Vol. III (1965), 196-244.
- [Gu04] Guy, Richard K., *Unsolved problems in number theory*. (2004), xviii+437.
- [Ma36] Mahler, Kurt, *Note on Hypothesis K of Hardy and Littlewood*. J. London Math. Soc. (1936),
  136-138.
-/

namespace Erdos322

/-- For `k ≥ 3`, the number of ordered representations of `n` as a sum of `k` many `k`th
powers of positive integers. The bases can be restricted to the interval from `1` to `n`,
since `x ≤ x ^ k` for positive `x`. -/
def representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card

/-- Mahler's identity, with hypotheses ensuring natural subtraction agrees with subtraction. -/
lemma cubic_mahler_identity (u v : ℕ) (h₁ : 9 * u ^ 4 ≤ 3 * u * v ^ 3)
    (h₂ : 9 * u ^ 3 * v ≤ v ^ 4) :
    (9 * u ^ 4) ^ 3 + (3 * u * v ^ 3 - 9 * u ^ 4) ^ 3 +
      (v ^ 4 - 9 * u ^ 3 * v) ^ 3 = v ^ 12 := by
  zify [h₁, h₂]
  ring

/-- The inequalities that make the three entries in Mahler's identity positive. -/
lemma cubic_mahler_positive (u v : ℕ) (hu : 0 < u) (huv : 4 * u ≤ v) :
    0 < 9 * u ^ 4 ∧ 9 * u ^ 4 < 3 * u * v ^ 3 ∧ 9 * u ^ 3 * v < v ^ 4 := by
  have hv : 0 < v := lt_of_lt_of_le (by positivity : 0 < 4 * u) huv
  have hcube := Nat.pow_le_pow_left huv 3
  have hu3 : 0 < u ^ 3 := pow_pos hu _
  have h3 : 3 * u ^ 3 < v ^ 3 := by nlinarith [hcube]
  have h9 : 9 * u ^ 3 < v ^ 3 := by nlinarith [hcube]
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      9 * u ^ 4 = (3 * u) * (3 * u ^ 3) := by ring
      _ < (3 * u) * v ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
  · calc
      9 * u ^ 3 * v < v ^ 3 * v := Nat.mul_lt_mul_of_pos_right h9 hv
      _ = v ^ 4 := by ring

/-- The ordered triple supplied by Mahler's identity. -/
def cubic_mahler_family (u v : ℕ) : Fin 3 → ℕ :=
  ![9 * u ^ 4, 3 * u * v ^ 3 - 9 * u ^ 4, v ^ 4 - 9 * u ^ 3 * v]

/-- Under `0 < u` and `4 * u ≤ v`, the family is a positive representation of `v¹²`. -/
lemma cubic_mahler_family_spec (u v : ℕ) (hu : 0 < u) (huv : 4 * u ≤ v) :
    (∀ i, 0 < cubic_mahler_family u v i) ∧
      ∑ i, (cubic_mahler_family u v i) ^ 3 = v ^ 12 := by
  obtain ⟨h₀, h₁, h₂⟩ := cubic_mahler_positive u v hu huv
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [cubic_mahler_family, h₀, h₁, h₂]
  · simpa [Fin.sum_univ_three, cubic_mahler_family] using
      cubic_mahler_identity u v h₁.le h₂.le

/-- For `v = 4 * t²`, the choices `1 ≤ u ≤ t²` give different positive triples. -/
lemma cubic_count_lower_bound (t : ℕ) :
    t ^ 2 ≤ representationCount 3 ((4 * t ^ 2) ^ 12) := by
  classical
  have hspec (u : Fin (t ^ 2)) :
      (∀ i, 0 < cubic_mahler_family (u.val + 1) (4 * t ^ 2) i) ∧
        ∑ i, (cubic_mahler_family (u.val + 1) (4 * t ^ 2) i) ^ 3 =
          (4 * t ^ 2) ^ 12 :=
    cubic_mahler_family_spec _ _ (Nat.succ_pos _) (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt u.isLt))
  have hbnd (u : Fin (t ^ 2)) (i : Fin 3) :
      cubic_mahler_family (u.val + 1) (4 * t ^ 2) i < (4 * t ^ 2) ^ 12 + 1 := by
    have hle : (cubic_mahler_family (u.val + 1) (4 * t ^ 2) i) ^ 3 ≤
        ∑ j, (cubic_mahler_family (u.val + 1) (4 * t ^ 2) j) ^ 3 :=
      Finset.single_le_sum
        (f := fun j : Fin 3 ↦ (cubic_mahler_family (u.val + 1) (4 * t ^ 2) j) ^ 3)
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le
      ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (hle.trans_eq (hspec u).2))
  let f : Fin (t ^ 2) → (Fin 3 → Fin ((4 * t ^ 2) ^ 12 + 1)) :=
    fun u i ↦ ⟨cubic_mahler_family (u.val + 1) (4 * t ^ 2) i, hbnd u i⟩
  have hinj : Function.Injective f := by
    intro u w h
    have hfirst : 9 * (u.val + 1) ^ 4 = 9 * (w.val + 1) ^ 4 :=
      congrArg (fun a : Fin 3 → Fin ((4 * t ^ 2) ^ 12 + 1) ↦ (a 0).val) h
    have hpow : (u.val + 1) ^ 4 = (w.val + 1) ^ 4 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hfirst
    have huv := Nat.pow_left_injective (by decide : 4 ≠ 0) hpow
    apply Fin.ext
    omega
  unfold representationCount
  calc
    t ^ 2 = (Finset.univ : Finset (Fin (t ^ 2))).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn f (by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec u).1, (hspec u).2⟩)
      hinj.injOn

/-- The real twenty-fourth root of the numbers in the family. -/
lemma cubic_parameter_rpow (t : ℕ) :
    (((4 * t ^ 2) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) = 2 * (t : ℝ) := by
  have hn : (4 * t ^ 2) ^ 12 = (2 * t) ^ 24 := by ring
  rw [hn, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  norm_num

/-- A cubic instance of the requested growth, independent of the main conjecture. -/
lemma cubic_growth : ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  refine ⟨1 / 24, by norm_num, ?_⟩
  have hinj : Function.Injective (fun t : ℕ ↦ (4 * t ^ 2) ^ 12) := by
    intro t s h
    have h1 := Nat.pow_left_injective (by decide : 12 ≠ 0) h
    have h2 : t ^ 2 = s ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h1
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) h2
  refine ((Set.Ici_infinite (3 : ℕ)).image hinj.injOn).mono ?_
  rintro n ⟨t, ht, rfl⟩
  change (((4 * t ^ 2) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) <
    (representationCount 3 ((4 * t ^ 2) ^ 12) : ℝ)
  rw [cubic_parameter_rpow]
  have ht' : 3 ≤ t := ht
  have hsmall : 2 * t < t ^ 2 := by nlinarith
  calc
    2 * (t : ℝ) < (t : ℝ) ^ 2 := by exact_mod_cast hsmall
    _ ≤ (representationCount 3 ((4 * t ^ 2) ^ 12) : ℝ) := by
      exact_mod_cast cubic_count_lower_bound t

/- ## A partial quartic result

The following independent construction gives only logarithmically many representations
along an exponential sequence. It does not prove the power-growth conjecture below.
-/

/-- The integer recurrence used for the partial quartic construction. -/
def quartic_pair : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | j + 1 =>
    let p := quartic_pair j
    (-8 * p.1 - 3 * p.2, 3 * p.1 - 5 * p.2)

/-- The quadratic form underlying the quartic identity. -/
def quartic_norm (a b : ℤ) : ℤ := a ^ 2 + a * b + b ^ 2

lemma quartic_norm_step (a b : ℤ) :
    quartic_norm (-8 * a - 3 * b) (3 * a - 5 * b) = 49 * quartic_norm a b := by
  unfold quartic_norm
  ring

lemma quartic_pair_norm (j : ℕ) :
    quartic_norm (quartic_pair j).1 (quartic_pair j).2 = 3 * 7 ^ (2 * j) := by
  induction j with
  | zero => norm_num [quartic_pair, quartic_norm]
  | succ j ih =>
    change quartic_norm (-8 * (quartic_pair j).1 - 3 * (quartic_pair j).2)
      (3 * (quartic_pair j).1 - 5 * (quartic_pair j).2) = _
    rw [quartic_norm_step, ih, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
    ring

/-- After the first step the two residues are fixed, reflecting idempotence modulo `7`. -/
lemma quartic_pair_mod_succ (j : ℕ) :
    (quartic_pair (j + 1)).1 % 7 = 3 ∧ (quartic_pair (j + 1)).2 % 7 = 5 := by
  induction j with
  | zero => norm_num [quartic_pair]
  | succ j ih =>
    change (-8 * (quartic_pair (j + 1)).1 - 3 * (quartic_pair (j + 1)).2) % 7 = 3 ∧
      (3 * (quartic_pair (j + 1)).1 - 5 * (quartic_pair (j + 1)).2) % 7 = 5
    constructor <;> omega

lemma quartic_pair_residues (j : ℕ) :
    (quartic_pair j).1 % 7 ≠ 0 ∧ (quartic_pair j).2 % 7 ≠ 0 ∧
      ((quartic_pair j).1 + (quartic_pair j).2) % 7 ≠ 0 := by
  cases j with
  | zero => norm_num [quartic_pair]
  | succ j =>
    obtain ⟨ha, hb⟩ := quartic_pair_mod_succ j
    norm_num [ha, hb, Int.add_emod]

lemma quartic_pair_nonzero (j : ℕ) :
    (quartic_pair j).1 ≠ 0 ∧ (quartic_pair j).2 ≠ 0 ∧
      (quartic_pair j).1 + (quartic_pair j).2 ≠ 0 := by
  obtain ⟨ha, hb, hab⟩ := quartic_pair_residues j
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact ha (by rw [h]; rfl)
  · intro h
    exact hb (by rw [h]; rfl)
  · intro h
    exact hab (by rw [h]; rfl)

lemma quartic_pair_first_not_dvd (j : ℕ) : ¬ 7 ∣ (quartic_pair j).1.natAbs := by
  intro h
  have hd : (7 : ℤ) ∣ (quartic_pair j).1 :=
    Int.natAbs_dvd_natAbs.mp (by simpa using h)
  exact (quartic_pair_residues j).1 (Int.emod_eq_zero_of_dvd hd)

/-- Elementary uniqueness of the power of `7` when its cofactor is not divisible by `7`. -/
lemma quartic_power_exponent_unique (a b r s : ℕ) (ha : ¬ 7 ∣ a) (hb : ¬ 7 ∣ b)
    (h : a * 7 ^ r = b * 7 ^ s) : r = s := by
  have hle (a b r s : ℕ) (ha : ¬ 7 ∣ a) (h : a * 7 ^ r = b * 7 ^ s) : s ≤ r := by
    by_contra hn
    have hrs : r < s := by omega
    have hc : a = b * 7 ^ (s - r) := by
      apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 7 ^ r)
      calc
        a * 7 ^ r = b * 7 ^ s := h
        _ = (b * 7 ^ (s - r)) * 7 ^ r := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrs.le]
    apply ha
    rw [hc]
    exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega : s - r ≠ 0)) b
  exact le_antisymm (hle b a s r hb h.symm) (hle a b r s ha h)

/-- Scaling the `j`th recurrence pair to the common norm at level `L`. -/
def quartic_scaled_pair (L j : ℕ) : ℤ × ℤ :=
  ((quartic_pair j).1 * 7 ^ (L - j), (quartic_pair j).2 * 7 ^ (L - j))

lemma quartic_norm_scale (a b t : ℤ) :
    quartic_norm (a * t) (b * t) = quartic_norm a b * t ^ 2 := by
  unfold quartic_norm
  ring

lemma quartic_scaled_norm (L j : ℕ) (hj : j ≤ L) :
    quartic_norm (quartic_scaled_pair L j).1 (quartic_scaled_pair L j).2 =
      3 * 7 ^ (2 * L) := by
  change quartic_norm ((quartic_pair j).1 * 7 ^ (L - j))
    ((quartic_pair j).2 * 7 ^ (L - j)) = _
  rw [quartic_norm_scale, quartic_pair_norm, ← pow_mul, mul_assoc, ← pow_add]
  rw [show 2 * j + (L - j) * 2 = 2 * L by omega]

lemma quartic_natAbs_fourth (z : ℤ) : (z.natAbs : ℤ) ^ 4 = z ^ 4 := by
  calc
    (z.natAbs : ℤ) ^ 4 = ((z.natAbs : ℤ) ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [Int.natAbs_sq]
    _ = z ^ 4 := by ring

/-- The ordered quadruple in the partial quartic construction. -/
def quartic_family (L j : ℕ) : Fin 4 → ℕ :=
  let p := quartic_scaled_pair L j
  ![p.1.natAbs, p.2.natAbs, (p.1 + p.2).natAbs, 2 * 7 ^ L]

lemma quartic_family_positive (L j : ℕ) : ∀ i, 0 < quartic_family L j i := by
  obtain ⟨ha, hb, hab⟩ := quartic_pair_nonzero j
  have ht : (7 : ℤ) ^ (L - j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hx : (quartic_scaled_pair L j).1 ≠ 0 := mul_ne_zero ha ht
  have hy : (quartic_scaled_pair L j).2 ≠ 0 := mul_ne_zero hb ht
  have hs : (quartic_scaled_pair L j).1 + (quartic_scaled_pair L j).2 ≠ 0 := by
    change (quartic_pair j).1 * 7 ^ (L - j) + (quartic_pair j).2 * 7 ^ (L - j) ≠ 0
    rw [← add_mul]
    exact mul_ne_zero hab ht
  intro i
  fin_cases i
  · exact Int.natAbs_pos.mpr hx
  · exact Int.natAbs_pos.mpr hy
  · exact Int.natAbs_pos.mpr hs
  · change 0 < (2 * 7 ^ L : ℕ)
    positivity

lemma quartic_family_sum (L j : ℕ) (hj : j ≤ L) :
    ∑ i, (quartic_family L j i) ^ 4 = 34 * 7 ^ (4 * L) := by
  have hnorm := quartic_scaled_norm L j hj
  have hid : (quartic_scaled_pair L j).1 ^ 4 + (quartic_scaled_pair L j).2 ^ 4 +
      ((quartic_scaled_pair L j).1 + (quartic_scaled_pair L j).2) ^ 4 +
      (2 * (7 : ℤ) ^ L) ^ 4 = 34 * 7 ^ (4 * L) := by
    calc
      _ = 2 * (quartic_norm (quartic_scaled_pair L j).1
          (quartic_scaled_pair L j).2) ^ 2 + (2 * (7 : ℤ) ^ L) ^ 4 := by
        unfold quartic_norm
        ring
      _ = _ := by
        rw [hnorm, show 2 * L = L * 2 by omega, show 4 * L = L * 4 by omega,
          pow_mul, pow_mul]
        ring
  rw [Fin.sum_univ_four]
  change (quartic_scaled_pair L j).1.natAbs ^ 4 +
    (quartic_scaled_pair L j).2.natAbs ^ 4 +
    ((quartic_scaled_pair L j).1 + (quartic_scaled_pair L j).2).natAbs ^ 4 +
    (2 * 7 ^ L) ^ 4 = 34 * 7 ^ (4 * L)
  zify
  simp only [← Int.natCast_natAbs, quartic_natAbs_fourth]
  exact hid

lemma quartic_family_first (L j : ℕ) :
    quartic_family L j 0 = (quartic_pair j).1.natAbs * 7 ^ (L - j) := by
  simp [quartic_family, quartic_scaled_pair, Int.natAbs_mul, Int.natAbs_pow]

/-- The first coordinate distinguishes all `L + 1` members of the family. -/
lemma quartic_family_injective (L : ℕ) :
    Function.Injective (fun j : Fin (L + 1) ↦ quartic_family L j.val) := by
  intro j k h
  have hfirst : (quartic_pair j.val).1.natAbs * 7 ^ (L - j.val) =
      (quartic_pair k.val).1.natAbs * 7 ^ (L - k.val) := by
    simpa only [quartic_family_first] using congrFun h 0
  have hexp := quartic_power_exponent_unique _ _ _ _
    (quartic_pair_first_not_dvd j.val) (quartic_pair_first_not_dvd k.val) hfirst
  apply Fin.ext
  have hj := j.isLt
  have hk := k.isLt
  omega

/-- A logarithmic lower bound for quartic representations, not the conjectured power bound. -/
lemma quartic_count_lower_bound (L : ℕ) :
    L + 1 ≤ representationCount 4 (34 * 7 ^ (4 * L)) := by
  classical
  have hspec (j : Fin (L + 1)) :
      (∀ i, 0 < quartic_family L j.val i) ∧
        ∑ i, (quartic_family L j.val i) ^ 4 = 34 * 7 ^ (4 * L) :=
    ⟨quartic_family_positive L j.val, quartic_family_sum L j.val (by omega)⟩
  have hbnd (j : Fin (L + 1)) (i : Fin 4) :
      quartic_family L j.val i < 34 * 7 ^ (4 * L) + 1 := by
    have hle : (quartic_family L j.val i) ^ 4 ≤
        ∑ k, (quartic_family L j.val k) ^ 4 :=
      Finset.single_le_sum (f := fun k : Fin 4 ↦ (quartic_family L j.val k) ^ 4)
        (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le
      ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (hle.trans_eq (hspec j).2))
  let f : Fin (L + 1) → (Fin 4 → Fin (34 * 7 ^ (4 * L) + 1)) :=
    fun j i ↦ ⟨quartic_family L j.val i, hbnd j i⟩
  have hinj : Function.Injective f := by
    intro j k h
    apply quartic_family_injective L
    funext i
    exact congrArg (fun a : Fin 4 → Fin (34 * 7 ^ (4 * L) + 1) ↦ (a i).val) h
  unfold representationCount
  calc
    L + 1 = (Finset.univ : Finset (Fin (L + 1))).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn f (by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec j).1, (hspec j).2⟩)
      hinj.injOn

/-- Quartic representation counts are unbounded; no positive-power rate is asserted. -/
lemma quartic_count_unbounded (M : ℕ) : ∃ n, M < representationCount 4 n := by
  exact ⟨34 * 7 ^ (4 * M), (Nat.lt_succ_self M).trans_le (quartic_count_lower_bound M)⟩

/- ## Exact reduction of the remaining question

These equivalences do not assert an upper bound. They specify the exact
quantifiers needed to disprove the conjecture, independently of either main proof.
-/

lemma not_power_growth_iff_eventually_le (f : ℕ → ℕ) :
    (¬ ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < (f n : ℝ)}.Infinite) ↔
      ∀ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (f n : ℝ) ≤ (n : ℝ) ^ c := by
  classical
  constructor
  · intro h c hc
    have hs : {n : ℕ | (n : ℝ) ^ c < (f n : ℝ)}.Finite :=
      Set.not_infinite.mp (fun hi ↦ h ⟨c, hc, hi⟩)
    obtain ⟨N, hN⟩ := hs.bddAbove
    refine ⟨N + 1, ?_⟩
    intro n hn
    by_contra hbad
    have hmem : n ∈ {n : ℕ | (n : ℝ) ^ c < (f n : ℝ)} := lt_of_not_ge hbad
    have hle : n ≤ N := hN hmem
    omega
  · intro h ⟨c, hc, hi⟩
    obtain ⟨N, hN⟩ := h c hc
    obtain ⟨n, hn, hgt⟩ := hi.exists_gt N
    exact (not_lt_of_ge (hN n hgt.le)) hn

/-- The proved cubic case rules out `k = 3` as a counterexample exponent. -/
lemma negation_iff_eventual_bounds :
    (¬ (∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite)) ↔
    ∃ k : ℕ, 4 ≤ k ∧ ∀ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → (representationCount k n : ℝ) ≤ (n : ℝ) ^ c := by
  classical
  constructor
  · intro h
    have hex : ∃ k : ℕ, 3 ≤ k ∧ ¬ (∃ c > (0 : ℝ),
        {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) := by
      obtain ⟨k, hk⟩ := not_forall.mp h
      exact ⟨k, Classical.not_imp.mp hk⟩
    obtain ⟨k, hk, hno⟩ := hex
    have hk3 : k ≠ 3 := by
      intro heq
      subst k
      exact hno cubic_growth
    exact ⟨k, by omega,
      (not_power_growth_iff_eventually_le (representationCount k)).mp hno⟩
  · rintro ⟨k, hk, hbound⟩ hpos
    exact ((not_power_growth_iff_eventually_le (representationCount k)).mpr hbound)
      (hpos k (by omega))

/--
Let $k\geq 3$ and $A\subset \mathbb{N}$ be the set of $k$th powers. What is the order of growth of $1_A^{(k)}(n)$, i.e. the number of representations of $n$ as the sum of $k$ many $k$th powers? Does there exist some $c>0$ and infinitely many $n$ such that $$1_A^{(k)}(n) >n^c?$$
-/
theorem erdos_322 : 
    ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite := by
  sorry

end Erdos322

theorem Erdos322.erdos_322.disproof : ¬ (type_of% @Erdos322.erdos_322) := sorry
