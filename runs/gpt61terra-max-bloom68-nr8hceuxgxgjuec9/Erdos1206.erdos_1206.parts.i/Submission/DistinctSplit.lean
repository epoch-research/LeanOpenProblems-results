import Submission.DistinctBridge

/-!
# A descent-free four-distinct coloring bridge

The classical statement excluding three cubes in arithmetic progression is not
proved here.  It is also not needed for the positive-density bridge.  In any
color class with no four-distinct cube collision, a nonconstant three-term
cube progression has a unique lower endpoint for its center.  Pointing each
center to that lower endpoint gives a forest: every arrow strictly decreases
its natural-number label.  A recursive two-coloring of that forest separates
the lower endpoint from the center.  Thus any four-distinct squarefree coloring
can be refined to twice as many colors, so that all color classes are cube-Sidon.

The refinement doubles the number of colors.  An independent elementary
squarefree-counting bound of `N / 2` compensates exactly, preserving the
explicit density `1 / (4 * r)` with no no-AP input.  We additionally prove
the no-AP statement when the center divides the sum of the endpoints, when
any root is zero, and when the center is `1` or a prime power.  We also reduce
the general no-AP statement exactly to a rational-point exclusion on the
Mordell curve `y² = x³ - 27`.  That exclusion, and hence the general
no-three-cubes theorem, is not proved here.  No coloring satisfying the four-distinct hypothesis is
constructed here, and no assertion of Erdős 1206 is proved unconditionally.
-/

open Filter Finset
open Erdos1206.Coloring
open Erdos1206.DistinctBridge
open Erdos1206.SquarefreeReduction

namespace Erdos1206.DistinctSplit

/-- A nonconstant progression has one root strictly on each side of its center. -/
lemma cube_ap_straddle {a b c : ℕ}
    (h : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3) (ha : a ≠ c) :
    (a < c ∧ c < b) ∨ (b < c ∧ c < a) := by
  rcases lt_or_gt_of_ne ha with hac | hca
  · have hp : a ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hac (by decide)
    have hq : c ^ 3 < b ^ 3 := by omega
    exact Or.inl ⟨hac, lt_of_pow_lt_pow_left' 3 hq⟩
  · have hp : c ^ 3 < a ^ 3 := Nat.pow_lt_pow_left hca (by decide)
    have hq : b ^ 3 < c ^ 3 := by omega
    exact Or.inr ⟨lt_of_pow_lt_pow_left' 3 hq, hca⟩

lemma cube_ap_sum_bounds {a b c : ℕ} (hc : 0 < c)
    (h : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3) :
    c < a + b ∧ a + b ≤ 2 * c := by
  have hl : a ^ 3 + b ^ 3 ≤ (a + b) ^ 3 :=
    pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by decide)
  have hu : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
    simpa using add_pow_le (Nat.zero_le a) (Nat.zero_le b) 3
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  constructor
  · by_contra! hsum
    have hp : (a + b) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hsum 3
    omega
  · by_contra! hsum
    have hp : (2 * c) ^ 3 < (a + b) ^ 3 := Nat.pow_lt_pow_left hsum (by decide)
    rw [mul_pow] at hp
    norm_num at hp
    omega

lemma cube_ap_of_sum {a b c : ℕ} (hc : 0 < c)
    (h : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3) (hsum : a + b = 2 * c) :
    a = c ∧ b = c := by
  have hz : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 = (c : ℤ) ^ 3 + (c : ℤ) ^ 3 := by
    exact_mod_cast h
  have hsz : (a : ℤ) + (b : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hsum
  have hb : (b : ℤ) = 2 * (c : ℤ) - (a : ℤ) := by omega
  rw [hb] at hz
  have hprod : (6 : ℤ) * (c : ℤ) * ((a : ℤ) - (c : ℤ)) ^ 2 = 0 := by
    nlinarith [hz]
  have hnonzero : (6 : ℤ) * (c : ℤ) ≠ 0 := by positivity
  have hsq : ((a : ℤ) - (c : ℤ)) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hnonzero
  have hsub : (a : ℤ) - (c : ℤ) = 0 := sq_eq_zero_iff.mp hsq
  have ha : a = c := by exact_mod_cast (sub_eq_zero.mp hsub)
  exact ⟨ha, by omega⟩

/-- A cube equal to twice a cube must be zero. -/
lemma cube_eq_double_cube {b c : ℕ} (h : b ^ 3 = c ^ 3 + c ^ 3) :
    b = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · subst c
    simpa using h
  have heq : b ^ 3 = 2 * c ^ 3 := by omega
  have hf := congrArg (fun n : ℕ => n.factorization 2) heq
  simp only [Nat.factorization_mul (by decide : 2 ≠ 0) (pow_ne_zero 3 hc),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two] at hf
  omega

/-- The full cube-progression conclusion holds when an endpoint or the center
is zero. -/
theorem cube_ap_of_zero {a b c : ℕ}
    (h : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3)
    (hz : a = 0 ∨ b = 0 ∨ c = 0) : a = c ∧ b = c := by
  rcases hz with rfl | rfl | rfl
  · have hb : b ^ 3 = c ^ 3 + c ^ 3 := by simpa using h
    obtain ⟨rfl, rfl⟩ := cube_eq_double_cube hb
    exact ⟨rfl, rfl⟩
  · have ha : a ^ 3 = c ^ 3 + c ^ 3 := by simpa using h
    obtain ⟨rfl, rfl⟩ := cube_eq_double_cube ha
    exact ⟨rfl, rfl⟩
  · simpa using h

/-- A solution for which the center divides the sum of the endpoints is constant. -/
theorem cube_ap_of_center_dvd_sum {a b c : ℕ}
    (h : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3) (hd : c ∣ a + b) :
    a = c ∧ b = c := by
  by_cases hc : c = 0
  · subst c
    simpa using h
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc
  obtain ⟨hl, hu⟩ := cube_ap_sum_bounds hcpos h
  obtain ⟨k, hk⟩ := hd
  have hklo : 1 < k := by
    by_contra! hk1
    have ht := Nat.mul_le_mul_left c hk1
    simp only [mul_one] at ht
    omega
  have hkhi : k ≤ 2 := by
    by_contra! hk2
    have ht := Nat.mul_le_mul_left c hk2
    omega
  have hk2 : k = 2 := by omega
  apply cube_ap_of_sum hcpos h
  rw [hk, hk2]
  omega

/-- In particular a prime center (hence a squarefree center) forces the
progression to be constant. -/
theorem cube_ap_of_prime_center {a b p : ℕ} (hp : p.Prime)
    (h : a ^ 3 + b ^ 3 = p ^ 3 + p ^ 3) : a = p ∧ b = p := by
  have hd : a + b ∣ 2 * p ^ 3 := by
    have hs : a + b ∣ a ^ 3 + b ^ 3 := (show Odd 3 by decide).nat_add_dvd_pow_add_pow a b
    simpa [h, two_mul] using hs
  have hlt : p < a + b := (cube_ap_sum_bounds hp.pos h).1
  have hpd : p ∣ a + b := by
    by_contra hnot
    have hcop : (a + b).Coprime (p ^ 3) := hp.coprime_pow_of_not_dvd hnot
    have htwo : a + b ∣ 2 := hcop.dvd_mul_right.mp hd
    have hle : a + b ≤ 2 := Nat.le_of_dvd (by decide) htwo
    have := hp.two_le
    omega
  exact cube_ap_of_center_dvd_sum h hpd

/-- Prime-power centers force a constant progression. -/
theorem cube_ap_of_prime_pow_center {a b p k : ℕ} (hp : p.Prime)
    (h : a ^ 3 + b ^ 3 = (p ^ k) ^ 3 + (p ^ k) ^ 3) :
    a = p ^ k ∧ b = p ^ k := by
  have hcpos : 0 < p ^ k := pow_pos hp.pos k
  have hlt : p ^ k < a + b := (cube_ap_sum_bounds hcpos h).1
  have hdiv : a + b ∣ 2 * p ^ (k * 3) := by
    have hs : a + b ∣ a ^ 3 + b ^ 3 := (show Odd 3 by decide).nat_add_dvd_pow_add_pow a b
    simpa only [h, two_mul, pow_mul] using hs
  obtain ⟨u, v, hu, hv, hsum⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have hu2 : u ≤ 2 := Nat.le_of_dvd (by decide) hu
  obtain ⟨e, he, hv_eq⟩ := (Nat.dvd_prime_pow hp).mp hv
  have hle : k ≤ e := by
    by_contra! he_lt
    have hpows : p ^ (e + 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
    have htwopow : 2 * p ^ e ≤ p ^ (e + 1) := by
      rw [pow_succ]
      nlinarith [hp.two_le, pow_pos hp.pos e]
    have husmall : u * p ^ e ≤ 2 * p ^ e := Nat.mul_le_mul_right _ hu2
    rw [hv_eq] at hsum
    omega
  have hcenter : p ^ k ∣ a + b := by
    rw [hsum, hv_eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow p hle) u
  exact cube_ap_of_center_dvd_sum h hcenter

/-- Every solution with a center equal to `1` or to a prime power is constant. -/
theorem cube_ap_of_one_or_prime_pow_center {a b c : ℕ}
    (hc : c = 1 ∨ IsPrimePow c)
    (h : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3) : a = c ∧ b = c := by
  rcases hc with rfl | hc
  · exact cube_ap_of_center_dvd_sum h (one_dvd _)
  · obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff c).mp hc
    subst c
    exact cube_ap_of_prime_pow_center hp h

/-- The natural-number statement also applies to nonnegative rational roots. -/
lemma noAP_rat_of_nat (hAP : NoThreeCubesInAP) {u v w : ℚ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : u ^ 3 + v ^ 3 = w ^ 3 + w ^ 3) : u = w ∧ v = w := by
  obtain ⟨U, hU⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hu)
  obtain ⟨V, hV⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hv)
  obtain ⟨W, hW⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hw)
  have hUq : (U : ℚ) = u * (u.den : ℚ) := by
    have he : (u.num : ℚ) = u * (u.den : ℚ) :=
      (div_eq_iff (by positivity : (u.den : ℚ) ≠ 0)).mp (Rat.num_div_den u)
    simpa only [hU, Int.cast_natCast] using he
  have hVq : (V : ℚ) = v * (v.den : ℚ) := by
    have he : (v.num : ℚ) = v * (v.den : ℚ) :=
      (div_eq_iff (by positivity : (v.den : ℚ) ≠ 0)).mp (Rat.num_div_den v)
    simpa only [hV, Int.cast_natCast] using he
  have hWq : (W : ℚ) = w * (w.den : ℚ) := by
    have he : (w.num : ℚ) = w * (w.den : ℚ) :=
      (div_eq_iff (by positivity : (w.den : ℚ) ≠ 0)).mp (Rat.num_div_den w)
    simpa only [hW, Int.cast_natCast] using he
  let D : ℕ := u.den * v.den * w.den
  let A : ℕ := U * v.den * w.den
  let B : ℕ := u.den * V * w.den
  let C : ℕ := u.den * v.den * W
  have hD : (D : ℚ) ≠ 0 := by dsimp [D]; positivity
  have hA : (A : ℚ) = u * (D : ℚ) := by
    simp only [A, D, Nat.cast_mul, hUq]
    ring
  have hB : (B : ℚ) = v * (D : ℚ) := by
    simp only [B, D, Nat.cast_mul, hVq]
    ring
  have hC : (C : ℚ) = w * (D : ℚ) := by
    simp only [C, D, Nat.cast_mul, hWq]
    ring
  have hNat : A ^ 3 + B ^ 3 = C ^ 3 + C ^ 3 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [hA, hB, hC]
    linear_combination (D : ℚ) ^ 3 * h
  obtain ⟨hAC, hBC⟩ := hAP A B C hNat
  constructor
  · have he : (A : ℚ) = (C : ℚ) := by exact_mod_cast hAC
    rw [hA, hC] at he
    exact mul_right_cancel₀ hD he
  · have he : (B : ℚ) = (C : ℚ) := by exact_mod_cast hBC
    rw [hB, hC] at he
    exact mul_right_cancel₀ hD he

/-- A nonconstant natural cube progression yields a rational point on
`y² = x³ - 27` with nonzero y-coordinate in `[-9, 9]`. -/
theorem cube_ap_gives_mordell_point {a b c : ℕ}
    (h : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3) (hne : a ≠ b) :
    ∃ x y : ℚ, y ≠ 0 ∧ -9 ≤ y ∧ y ≤ 9 ∧ y ^ 2 = x ^ 3 - 27 := by
  have hsumNat : 0 < a + b := by omega
  have hsumpos : 0 < (a : ℚ) + (b : ℚ) := by exact_mod_cast hsumNat
  have hsum : ((a : ℚ) + (b : ℚ)) ≠ 0 := hsumpos.ne'
  have hsub : (a : ℚ) - (b : ℚ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hne
  have hq : (a : ℚ) ^ 3 + (b : ℚ) ^ 3 = (c : ℚ) ^ 3 + (c : ℚ) ^ 3 := by
    exact_mod_cast h
  refine ⟨6 * (c : ℚ) / ((a : ℚ) + b),
    9 * ((a : ℚ) - b) / ((a : ℚ) + b), ?_, ?_, ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (by norm_num) hsub) hsum
  · apply (le_div_iff₀ hsumpos).2
    have ha : (0 : ℚ) ≤ a := by positivity
    nlinarith
  · apply (div_le_iff₀ hsumpos).2
    have hb : (0 : ℚ) ≤ b := by positivity
    nlinarith
  · field_simp
    nlinarith [hq]

/-- The exact residual Diophantine input for nonnegative roots: no rational
point on `y²=x³-27` with nonzero `y` in `[-9,9]`. -/
theorem noThreeCubes_iff_mordell_strip :
    NoThreeCubesInAP ↔ ∀ x y : ℚ, -9 ≤ y → y ≤ 9 → y ^ 2 = x ^ 3 - 27 → y = 0 := by
  constructor
  · intro hAP x y hyl hyu hcurve
    have hx : 0 ≤ x := by
      by_contra! hxneg
      have hcube : x ^ 3 < 0 := (show Odd 3 by decide).pow_neg hxneg
      nlinarith [sq_nonneg y]
    have hu : 0 ≤ 9 + y := by linarith
    have hv : 0 ≤ 9 - y := by linarith
    have hw : 0 ≤ 3 * x := by positivity
    have hq : (9 + y) ^ 3 + (9 - y) ^ 3 = (3 * x) ^ 3 + (3 * x) ^ 3 := by
      nlinarith [hcurve]
    obtain ⟨huw, hvw⟩ := noAP_rat_of_nat hAP hu hv hw hq
    linarith
  · intro hstrip a b c h
    by_cases hab : a = b
    · subst b
      have hp : a ^ 3 = c ^ 3 := by omega
      have ha : a = c := Nat.pow_left_injective (by decide : 3 ≠ 0) hp
      exact ⟨ha, ha⟩
    · obtain ⟨x, y, hy, hyl, hyu, he⟩ := cube_ap_gives_mordell_point h hab
      exact False.elim (hy (hstrip x y hyl hyu he))

/-- `a` is the lower endpoint of a monochromatic nonconstant cube progression
centered at `c`, with all three roots squarefree. -/
def LowerWitness {r : ℕ} (χ : ℕ → Fin r) (c a : ℕ) : Prop :=
  ∃ b : ℕ, Squarefree a ∧ Squarefree b ∧ Squarefree c ∧
    χ a = χ c ∧ χ b = χ c ∧ a < c ∧ c < b ∧
    a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3

lemma lowerWitness_lt {r : ℕ} {χ : ℕ → Fin r} {c a : ℕ}
    (h : LowerWitness χ c a) : a < c := by
  rcases h with ⟨b, ha, hb, hc, hac, hbc, halt, hcub, heq⟩
  exact halt

/-- Two different lower endpoints of the same center would give a forbidden
four-distinct collision. -/
theorem lowerWitness_unique {r : ℕ} {χ : ℕ → Fin r}
    (hχ : GlobalNoMonoDistinctCubeCollisions χ) {c a a' : ℕ}
    (h₁ : LowerWitness χ c a) (h₂ : LowerWitness χ c a') : a = a' := by
  rcases h₁ with ⟨b, ha, hb, hc, hac, hbc, halt, hcub, heq⟩
  rcases h₂ with ⟨b', ha', hb', hc', ha'c, hb'c, ha'lt, hcub', heq'⟩
  by_contra hne
  have hbb' : b ≠ b' := by
    intro hbb
    have hp : a ^ 3 = a' ^ 3 := by rw [hbb] at heq; omega
    exact hne (Nat.pow_left_injective (by decide : 3 ≠ 0) hp)
  exact hχ a b a' b' ha hb ha' hb'
    (hac.trans hbc.symm) (hac.trans ha'c.symm) (hac.trans hb'c.symm)
    (by omega) hne (by omega) (by omega) hbb' (by omega) (by omega)

/-- The forest two-coloring.  It is defined for any initial coloring; uniqueness
of predecessors is only needed in the correctness theorem below. -/
noncomputable def splitBit {r : ℕ} (χ : ℕ → Fin r) (n : ℕ) : Fin 2 := by
  classical
  exact if h : ∃ a, LowerWitness χ n a then
    splitBit χ (Classical.choose h) + 1
  else 0
termination_by n
decreasing_by
  exact lowerWitness_lt (Classical.choose_spec h)

/-- Every forbidden lower-center pair receives opposite split bits. -/
theorem splitBit_ne_of_lower {r : ℕ} {χ : ℕ → Fin r}
    (hχ : GlobalNoMonoDistinctCubeCollisions χ) {c a : ℕ}
    (hw : LowerWitness χ c a) : splitBit χ c ≠ splitBit χ a := by
  classical
  have hex : ∃ x, LowerWitness χ c x := ⟨a, hw⟩
  rw [splitBit, dif_pos hex]
  have ha : Classical.choose hex = a := lowerWitness_unique hχ (Classical.choose_spec hex) hw
  rw [ha]
  have htoggle : ∀ i : Fin 2, i + 1 ≠ i := by decide
  exact htoggle _

/-- A coloring of `2r` colors, refining the original one. -/
noncomputable def refined {r : ℕ} (χ : ℕ → Fin r) (n : ℕ) : Fin (r * 2) :=
  finProdFinEquiv (χ n, splitBit χ n)

lemma refined_components {r : ℕ} {χ : ℕ → Fin r} {a b : ℕ}
    (h : refined χ a = refined χ b) :
    χ a = χ b ∧ splitBit χ a = splitBit χ b := by
  have hp : (χ a, splitBit χ a) = (χ b, splitBit χ b) :=
    finProdFinEquiv.injective h
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- The refined coloring excludes all nonconstant monochromatic cube APs on
squarefree roots, without assuming Legendre's theorem. -/
theorem refined_no_mono_cube_ap {r : ℕ} {χ : ℕ → Fin r}
    (hχ : GlobalNoMonoDistinctCubeCollisions χ) {a b c : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c)
    (hac : refined χ a = refined χ c) (hbc : refined χ b = refined χ c)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3) : a = c ∧ b = c := by
  by_cases haeq : a = c
  · have hp : b ^ 3 = c ^ 3 := by rw [haeq] at heq; omega
    exact ⟨haeq, Nat.pow_left_injective (by decide : 3 ≠ 0) hp⟩
  have hac' := refined_components hac
  have hbc' := refined_components hbc
  rcases cube_ap_straddle heq haeq with ⟨halt, hcub⟩ | ⟨hblt, hcua⟩
  · have hw : LowerWitness χ c a :=
      ⟨b, ha, hb, hc, hac'.1, hbc'.1, halt, hcub, heq⟩
    exact False.elim ((splitBit_ne_of_lower hχ hw) hac'.2.symm)
  · have heq' : b ^ 3 + a ^ 3 = c ^ 3 + c ^ 3 := by omega
    have hw : LowerWitness χ c b :=
      ⟨a, hb, ha, hc, hbc'.1, hac'.1, hblt, hcua, heq'⟩
    exact False.elim ((splitBit_ne_of_lower hχ hw) hbc'.2.symm)

/-- The original four-distinct condition passes to any refinement. -/
theorem refined_no_mono_distinct {r : ℕ} {χ : ℕ → Fin r}
    (hχ : GlobalNoMonoDistinctCubeCollisions χ) :
    GlobalNoMonoDistinctCubeCollisions (refined χ) := by
  intro a b c d ha hb hc hd hab hac had hneab hneac hnead hnebc hnebd hnecd heq
  exact hχ a b c d ha hb hc hd (refined_components hab).1
    (refined_components hac).1 (refined_components had).1
    hneab hneac hnead hnebc hnebd hnecd heq

/-- Four-distinct exclusions and just monochromatic squarefree AP exclusions
suffice for the full Sidon collision condition. -/
theorem global_of_distinct_and_no_mono_ap {r : ℕ} {χ : ℕ → Fin r}
    (hχ : GlobalNoMonoDistinctCubeCollisions χ)
    (hAP : ∀ a b c : ℕ, Squarefree a → Squarefree b → Squarefree c →
      χ a = χ c → χ b = χ c → a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3 → a = c ∧ b = c) :
    GlobalNoMonoCubeCollisions χ := by
  intro a b c d ha hb hc hd habc hacc hadc heq
  by_cases hac : a = c
  · have hp : b ^ 3 = d ^ 3 := by rw [← hac] at heq; omega
    exact Or.inl ⟨hac, Nat.pow_left_injective (by decide : 3 ≠ 0) hp⟩
  by_cases had : a = d
  · have hp : b ^ 3 = c ^ 3 := by rw [← had] at heq; omega
    exact Or.inr ⟨had, Nat.pow_left_injective (by decide : 3 ≠ 0) hp⟩
  by_cases hbc : b = c
  · have hp : a ^ 3 = d ^ 3 := by rw [← hbc] at heq; omega
    exact Or.inr ⟨Nat.pow_left_injective (by decide : 3 ≠ 0) hp, hbc⟩
  by_cases hbd : b = d
  · have hp : a ^ 3 = c ^ 3 := by rw [← hbd] at heq; omega
    exact Or.inl ⟨Nat.pow_left_injective (by decide : 3 ≠ 0) hp, hbd⟩
  by_cases hab : a = b
  · subst b
    obtain ⟨hca, hda⟩ := hAP c d a hc hd ha hacc.symm hadc.symm heq.symm
    exact Or.inl ⟨hca.symm, hda.symm⟩
  by_cases hcd : c = d
  · subst d
    obtain ⟨hac', hbc'⟩ := hAP a b c ha hb hc hacc (habc.symm.trans hacc) heq
    exact Or.inl ⟨hac', hbc'⟩
  exact False.elim (hχ a b c d ha hb hc hd habc hacc hadc hab hac had hbc hbd hcd heq)

/-- A four-distinct squarefree coloring can always be refined to a full
cube-Sidon coloring, with twice as many colors and no no-AP hypothesis. -/
theorem refined_global_no_mono {r : ℕ} {χ : ℕ → Fin r}
    (hχ : GlobalNoMonoDistinctCubeCollisions χ) :
    GlobalNoMonoCubeCollisions (refined χ) := by
  apply global_of_distinct_and_no_mono_ap (refined_no_mono_distinct hχ)
  intro a b c ha hb hc hac hbc heq
  exact refined_no_mono_cube_ap hχ ha hb hc hac hbc heq

/-- Existential form of the refinement, including explicit preservation of
original colors. -/
theorem exists_full_refinement {r : ℕ} {χ : ℕ → Fin r}
    (hχ : GlobalNoMonoDistinctCubeCollisions χ) :
    ∃ ψ : ℕ → Fin (r * 2), GlobalNoMonoCubeCollisions ψ ∧
      ∀ a b : ℕ, ψ a = ψ b → χ a = χ b := by
  exact ⟨refined χ, refined_global_no_mono hχ,
    fun _ _ h => (refined_components h).1⟩

/-- For `j ≥ 1`, bound the reciprocal odd square by a telescoping term. -/
lemma odd_inv_sq_le (j : ℕ) (hj : 0 < j) :
    (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2) ≤
      (1 / 4 : ℝ) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
  have h0 : 0 < (j : ℝ) := by exact_mod_cast hj
  have h1 : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ 1 / (4 * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith
    _ = _ := by
      push_cast
      field_simp
      ring

lemma odd_inv_sq_sum_le (N : ℕ) :
    (∑ j ∈ Ico 1 (N + 1), (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / 4 := by
  have htel : (∑ j ∈ Ico 1 (N + 1),
        ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) =
        1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    have heq : (∑ j ∈ Ico 1 (N + 1),
          ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) =
          - ∑ j ∈ Ico 1 (N + 1), (1 / ((j + 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [heq, Finset.sum_Ico_sub (fun j : ℕ => (1 : ℝ) / (j : ℝ)) (by omega : 1 ≤ N + 1)]
    norm_num
  calc
    _ ≤ ∑ j ∈ Ico 1 (N + 1), (1 / 4 : ℝ) *
        (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact odd_inv_sq_le j (by have := (mem_Ico.mp hj).1; omega)
    _ = (1 / 4 : ℝ) * (∑ j ∈ Ico 1 (N + 1),
        (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) := by rw [Finset.mul_sum]
    _ ≤ 1 / 4 := by
      rw [htel]
      have hnonneg : 0 ≤ (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
      nlinarith

/-- Integers ≤ N covered by squares of odd numbers at least 3. -/
noncomputable def oddSquareMultiples (N : ℕ) : Finset ℕ :=
  (Ico 1 (N + 1)).biUnion (fun j => (Ioc 0 N).filter (fun n => (2 * j + 1) ^ 2 ∣ n))

lemma oddSquareMultiples_card_le (N : ℕ) :
    ((oddSquareMultiples N).card : ℝ) ≤ (N : ℝ) / 4 := by
  classical
  have hcard : (oddSquareMultiples N).card ≤
      ∑ j ∈ Ico 1 (N + 1), N / (2 * j + 1) ^ 2 := by
    unfold oddSquareMultiples
    refine Finset.card_biUnion_le.trans ?_
    apply Finset.sum_le_sum
    intro j hj
    exact (Nat.Ioc_filter_dvd_card_eq_div N ((2 * j + 1) ^ 2)).le
  calc
    ((oddSquareMultiples N).card : ℝ) ≤
        ∑ j ∈ Ico 1 (N + 1), ((N / (2 * j + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ j ∈ Ico 1 (N + 1),
        (N : ℝ) * ((1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2)) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        ((N / (2 * j + 1) ^ 2 : ℕ) : ℝ) ≤
            (N : ℝ) / (((2 * j + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; ring
    _ = (N : ℝ) * (∑ j ∈ Ico 1 (N + 1),
        ((1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2))) := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 / 4) :=
      mul_le_mul_of_nonneg_left (odd_inv_sq_sum_le N) (by positivity)
    _ = _ := by ring

/-- At least half of `[1,N]` is squarefree, uniformly in `N`. -/
theorem squarefreeInterval_card_half (N : ℕ) : N ≤ 2 * (squarefreeInterval N).card := by
  classical
  let fourMultiples := (Ioc 0 N).filter (fun n => 4 ∣ n)
  let bad := (Icc 1 N).filter (fun n => ¬ Squarefree n)
  have hcover : bad ⊆ fourMultiples ∪ oddSquareMultiples N := by
    intro n hn
    obtain ⟨hnI, hns⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    have hn0 : 0 < n := by omega
    obtain ⟨k, hk2, hdiv⟩ := exists_nontrivial_square_dvd hn0 hns
    by_cases hk_even : 2 ∣ k
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ioc.mpr ⟨hn0, hnN⟩, ?_⟩
      have hfour : 4 ∣ k ^ 2 := by
        obtain ⟨q, hq⟩ := hk_even
        rw [hq]
        refine ⟨q ^ 2, ?_⟩
        ring
      exact hfour.trans hdiv
    · apply Finset.mem_union_right
      have hkN : k ≤ N :=
        ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans (Nat.le_of_dvd hn0 hdiv)).trans hnN
      have hkmod : k % 2 = 1 := by
        have hmodlt := Nat.mod_lt k (by decide : 0 < 2)
        have hmodne : k % 2 ≠ 0 := fun hh => hk_even (Nat.dvd_of_mod_eq_zero hh)
        omega
      let j := k / 2
      have hjpos : 1 ≤ j := by dsimp [j]; omega
      have hjN : j < N + 1 := by dsimp [j]; omega
      have hkform : 2 * j + 1 = k := by dsimp [j]; omega
      apply Finset.mem_biUnion.mpr
      refine ⟨j, Finset.mem_Ico.mpr ⟨hjpos, hjN⟩, ?_⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Ioc.mpr ⟨hn0, hnN⟩, by simpa only [hkform] using hdiv⟩
  have hfour : (fourMultiples.card : ℝ) ≤ (N : ℝ) / 4 := by
    calc
      _ = ((N / 4 : ℕ) : ℝ) := by simp [fourMultiples, Nat.Ioc_filter_dvd_card_eq_div]
      _ ≤ (N : ℝ) / 4 := by exact Nat.cast_div_le
  have hbad : (bad.card : ℝ) ≤ (N : ℝ) / 2 := by
    have hcount : bad.card ≤ fourMultiples.card + (oddSquareMultiples N).card :=
      (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hcountR : (bad.card : ℝ) ≤ (fourMultiples.card : ℝ) + (oddSquareMultiples N).card := by
      exact_mod_cast hcount
    nlinarith [oddSquareMultiples_card_le N]
  have hpartition : (squarefreeInterval N).card + bad.card = N := by
    simpa [squarefreeInterval, bad] using
      (Finset.card_filter_add_card_filter_not (s := Icc 1 N) Squarefree)
  have hpartitionR : ((squarefreeInterval N).card : ℝ) + (bad.card : ℝ) = N := by
    exact_mod_cast hpartition
  have hreal : (N : ℝ) ≤ 2 * ((squarefreeInterval N).card : ℝ) := by nlinarith
  exact_mod_cast hreal

/-- Explicit `1/(4r)` bound, with only the four-distinct coloring hypothesis.
The elementary half-density of squarefree integers compensates for the extra
bit used in the refinement. -/
theorem distinct_coloring_explicit_density {r : ℕ} (hr : 0 < r)
    (χ : ℕ → Fin r) (hχ : GlobalNoMonoDistinctCubeCollisions χ) :
    ∀ N : ℕ, ∃ S : Finset ℕ,
      S ⊆ (squarefreeInterval N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧
      (1 / (4 * (r : ℝ))) * (N : ℝ) ≤ (S.card : ℝ) := by
  classical
  have hr2 : 0 < r * 2 := by omega
  intro N
  let χN : ↥(squarefreeInterval N) → Fin (r * 2) := fun n => refined χ n.1
  obtain ⟨i, hi⟩ := exists_large_colorFiber hr2 χN
  have hfiber : CubeSidon (colorFiber χN i) :=
    global_colorFiber_sidon (refined_global_no_mono hχ) N i
  refine ⟨(colorFiber χN i).image (fun n => n ^ 3),
    Finset.image_subset_image (colorFiber_subset χN i),
    (cubeSidon_iff_image _).1 hfiber, ?_⟩
  rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by decide : 3 ≠ 0))]
  have hnat : N ≤ (4 * r) * (colorFiber χN i).card := by
    calc
      N ≤ 2 * (squarefreeInterval N).card := squarefreeInterval_card_half N
      _ ≤ 2 * ((r * 2) * (colorFiber χN i).card) := Nat.mul_le_mul_left 2 hi
      _ = (4 * r) * (colorFiber χN i).card := by ring
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hdenom : 0 < 4 * (r : ℝ) := by positivity
  have hcardR : (N : ℝ) ≤ 4 * (r : ℝ) * ((colorFiber χN i).card : ℝ) := by
    exact_mod_cast hnat
  have hratio : (N : ℝ) / (4 * (r : ℝ)) ≤ ((colorFiber χN i).card : ℝ) := by
    apply (div_le_iff₀ hdenom).2
    nlinarith [hcardR]
  convert hratio using 1; ring

/-- The four-distinct coloring hypothesis alone implies the original
positive-density assertion; no separate no-three-cubes input is needed. -/
theorem erdos1206_of_distinct_coloring {r : ℕ} (hr : 0 < r)
    (χ : ℕ → Fin r) (hχ : GlobalNoMonoDistinctCubeCollisions χ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨1 / (4 * (r : ℝ)), by positivity, ?_⟩
  filter_upwards [Filter.Eventually.of_forall (distinct_coloring_explicit_density hr χ hχ)]
    with N hN
  obtain ⟨S, hsub, hs, hcard⟩ := hN
  have hinterval : squarefreeInterval N ⊆ Icc 1 N := by
    classical
    exact Finset.filter_subset _ _
  exact ⟨S, hsub.trans (Finset.image_subset_image hinterval), hs, hcard⟩

#print axioms cube_ap_straddle
#print axioms cube_ap_of_zero
#print axioms cube_ap_of_center_dvd_sum
#print axioms cube_ap_of_prime_center
#print axioms cube_ap_of_one_or_prime_pow_center
#print axioms cube_ap_gives_mordell_point
#print axioms noThreeCubes_iff_mordell_strip
#print axioms lowerWitness_unique
#print axioms splitBit_ne_of_lower
#print axioms refined_no_mono_cube_ap
#print axioms refined_global_no_mono
#print axioms exists_full_refinement
#print axioms squarefreeInterval_card_half
#print axioms distinct_coloring_explicit_density
#print axioms erdos1206_of_distinct_coloring

end Erdos1206.DistinctSplit
