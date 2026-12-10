import Submission.Counterexample.Parameters
import Submission.Counterexample.Tree
import Submission.Counterexample.CanonicalPolynomial
import Submission.Counterexample.PolynomialResidues
import Submission.Counterexample.Coprime

/-!
# Exact fibers of the compact scalar and injectivity of the positive lift

The canonical scalar changes by `modulus * count` within each observation fiber,
whereas the compact scalar is constant there as an integer. The canonical
frontier polynomial distinguishes the fibers modulo `modulus`. The congruence
`cubeSize * compact + multiplier * canonical = 0` then transfers this distinction
to the compact scalar, since the multiplier is coprime to the modulus.

Consequently `value = modulus * count + compact` distinguishes all Boolean trees.
No coordinate-weight representation is needed.
-/

namespace Erdos1Counterexample

/-- Within an observation fiber, the canonical difference is exactly the modulus
 times the count difference. -/
theorem canonical_sub_of_observe_eq (k : ℕ) {x y : Cube k}
    (hobs : observe k x = observe k y) :
    (canonical k x : ℤ) - canonical k y =
      (modulus k : ℤ) * ((count k x : ℤ) - count k y) := by
  induction k with
  | zero => simp only [canonical, count, modulus_zero, Nat.cast_one, one_mul]
  | succ k ih =>
      rcases x with ⟨xl, xb, xr⟩
      rcases y with ⟨yl, yb, yr⟩
      have hd : (count k xl : ℤ) - count k xr =
          (count k yl : ℤ) - count k yr := congrArg Prod.fst hobs
      have hl := ih (congrArg (fun z => z.2.1) hobs)
      have hr := ih (congrArg (fun z => z.2.2) hobs)
      have hdiff : (count k xl : ℤ) - count k yl =
          (count k xr : ℤ) - count k yr := by omega
      have hab : (alpha k : ℤ) + beta k = 2 * (radix k : ℤ) := by
        exact_mod_cast alpha_add_beta k
      calc
        (canonical (k + 1) (xl, xb, xr) : ℤ) - canonical (k + 1) (yl, yb, yr) =
            (alpha k : ℤ) * ((canonical k xl : ℤ) - canonical k yl) +
            (beta k : ℤ) * ((canonical k xr : ℤ) - canonical k yr) +
            (modulus (k + 1) : ℤ) * ((xb.toNat : ℤ) - yb.toNat) := by
          simp only [canonical, Nat.cast_add, Nat.cast_mul]
          ring
        _ = (modulus (k + 1) : ℤ) *
            (2 * ((count k xr : ℤ) - count k yr) + ((xb.toNat : ℤ) - yb.toNat)) := by
          rw [hl, hr, hdiff]
          simp only [modulus_succ, Nat.cast_mul]
          linear_combination (modulus k : ℤ) * ((count k xr : ℤ) - count k yr) * hab
        _ = (modulus (k + 1) : ℤ) *
            ((count (k + 1) (xl, xb, xr) : ℤ) - count (k + 1) (yl, yb, yr)) := by
          congr 1
          simp only [count, Nat.cast_add]
          omega

/-- The compact scalar is constant on each observation fiber as an integer,
not merely modulo the modulus. -/
theorem compact_eq_of_observe_eq (k : ℕ) {x y : Cube k}
    (hobs : observe k x = observe k y) : compact k x = compact k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases x with ⟨xl, xb, xr⟩
      rcases y with ⟨yl, yb, yr⟩
      have hd : (count k xl : ℤ) - count k xr =
          (count k yl : ℤ) - count k yr := congrArg Prod.fst hobs
      have hl : observe k xl = observe k yl := congrArg (fun z => z.2.1) hobs
      have hr : observe k xr = observe k yr := congrArg (fun z => z.2.2) hobs
      have hcan : (canonical k xl : ℤ) - canonical k yl =
          (canonical k xr : ℤ) - canonical k yr := by
        rw [canonical_sub_of_observe_eq k hl, canonical_sub_of_observe_eq k hr]
        congr 1
        omega
      simp only [compact]
      rw [ih hr]
      linear_combination -(multiplier k : ℤ) * hcan

/-- The front polynomial's finite-set sum is also the full sum on the subtype
of fronts, as required by the general polynomial residue theorem. -/
theorem frontPoly_eq_sum_fronts (k : ℕ) :
    frontPoly k = ∑ x : {x : Cube k // x ∈ fronts k},
      (Polynomial.X : Polynomial ℤ) ^ canonical k x.val := by
  classical
  exact (Finset.sum_coe_sort (fronts k)
    (fun x => (Polynomial.X : Polynomial ℤ) ^ canonical k x)).symm

/-- Canonical residues are distinct on the actual front representatives. -/
theorem canonical_front_residue_injective (k : ℕ) :
    Function.Injective (fun x : {x : Cube k // x ∈ fronts k} =>
      (canonical k x.val : ZMod (modulus k))) := by
  classical
  apply polynomial_residues_injective
    (fun x : {x : Cube k // x ∈ fronts k} => canonical k x.val)
    (cubeSize k) (modulus k) (modulus_pos k) (cubeSize_coprime_modulus k)
    (by simpa only [Fintype.card_coe] using fronts_card k) (fullPoly k)
  rw [← frontPoly_eq_sum_fronts]
  exact canonical_frontier_identity k

/-- Observational equality implies equality of the canonical residues. -/
theorem canonical_residue_eq_of_observe_eq (k : ℕ) {x y : Cube k}
    (hobs : observe k x = observe k y) :
    (canonical k x : ZMod (modulus k)) = canonical k y := by
  have h := congrArg (fun z : ℤ => (z : ZMod (modulus k)))
    (canonical_sub_of_observe_eq k hobs)
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, sub_eq_zero] using h

/-- Canonical residues determine the observation of any tree, not just a front. -/
theorem observe_eq_of_canonical_residue_eq (k : ℕ) {x y : Cube k}
    (hcan : (canonical k x : ZMod (modulus k)) = canonical k y) :
    observe k x = observe k y := by
  obtain ⟨xf, hxf, hox⟩ := front_exists k x
  obtain ⟨yf, hyf, hoy⟩ := front_exists k y
  have hfront : (⟨xf, (mem_fronts k xf).mpr hxf⟩ : {x : Cube k // x ∈ fronts k}) =
      ⟨yf, (mem_fronts k yf).mpr hyf⟩ :=
    canonical_front_residue_injective k
      ((canonical_residue_eq_of_observe_eq k hox).trans
        (hcan.trans (canonical_residue_eq_of_observe_eq k hoy).symm))
  exact hox.symm.trans ((congrArg (observe k) (congrArg Subtype.val hfront)).trans hoy)

/-- Canonical residues identify precisely the observation fibers. -/
theorem canonical_residue_eq_iff_observe_eq (k : ℕ) (x y : Cube k) :
    (canonical k x : ZMod (modulus k)) = canonical k y ↔ observe k x = observe k y :=
  ⟨observe_eq_of_canonical_residue_eq k, canonical_residue_eq_of_observe_eq k⟩

/-- The exact divisibility behind the compact/canonical modular relation.
The successor proof uses the three-block identity from §7 of the audit;
only the right child's induction hypothesis is needed. -/
theorem compact_canonical_dvd (k : ℕ) (x : Cube k) :
    (modulus k : ℤ) ∣ (cubeSize k : ℤ) * compact k x +
      (multiplier k : ℤ) * canonical k x := by
  induction k with
  | zero => simp only [modulus_zero, Nat.cast_one, one_dvd]
  | succ k ih =>
      rcases x with ⟨l, b, r⟩
      obtain ⟨t, ht⟩ := ih r
      have hle : modulus k ≤ 2 * cubeSize k := by
        have h := modulus_le_cubeSize k
        omega
      refine ⟨-2 * (multiplier k : ℤ) * canonical k l +
        (multiplier (k + 1) : ℤ) * b.toNat + 2 * (cubeSize k : ℤ) * t, ?_⟩
      simp only [compact, canonical, cubeSize_succ, multiplier_succ, modulus_succ,
        alpha, beta, radix, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (modulus_le_cubeSize k), Nat.cast_sub hle]
      linear_combination
        2 * (cubeSize k : ℤ) * (2 * (cubeSize k : ℤ) - modulus k) * ht

/-- The divisibility identity expressed directly in the residue ring. -/
theorem compact_canonical_zmod (k : ℕ) (x : Cube k) :
    (cubeSize k : ZMod (modulus k)) * (compact k x : ZMod (modulus k)) +
      (multiplier k : ZMod (modulus k)) * canonical k x = 0 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (compact_canonical_dvd k x)
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h

/-- The multiplier is a unit, so compact residues also determine observations. -/
theorem observe_eq_of_compact_residue_eq (k : ℕ) {x y : Cube k}
    (hcompact : (compact k x : ZMod (modulus k)) = compact k y) :
    observe k x = observe k y := by
  apply observe_eq_of_canonical_residue_eq k
  have hx := compact_canonical_zmod k x
  have hy := compact_canonical_zmod k y
  rw [hcompact] at hx
  have hmul : (multiplier k : ZMod (modulus k)) * canonical k x =
      (multiplier k : ZMod (modulus k)) * canonical k y :=
    add_left_cancel (hx.trans hy.symm)
  exact ((ZMod.isUnit_iff_coprime _ _).mpr
    (multiplier_coprime_modulus k)).mul_left_cancel hmul

/-- Compact residues identify precisely the observation fibers. -/
theorem compact_residue_eq_iff_observe_eq (k : ℕ) (x y : Cube k) :
    (compact k x : ZMod (modulus k)) = compact k y ↔ observe k x = observe k y :=
  ⟨observe_eq_of_compact_residue_eq k,
    fun h => congrArg (fun z : ℤ => (z : ZMod (modulus k))) (compact_eq_of_observe_eq k h)⟩

/-- The integer fibers of the compact scalar are exactly the observation fibers. -/
theorem compact_eq_iff_observe_eq (k : ℕ) (x y : Cube k) :
    compact k x = compact k y ↔ observe k x = observe k y :=
  ⟨fun h => observe_eq_of_compact_residue_eq k
      (congrArg (fun z : ℤ => (z : ZMod (modulus k))) h),
    compact_eq_of_observe_eq k⟩

/-- Reduction of the positive lift modulo the modulus discards its count term. -/
@[simp] theorem value_zmod (k : ℕ) (x : Cube k) :
    (value k x : ZMod (modulus k)) = compact k x := by
  simp only [value, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add]

/-- The positive lift distinguishes all Boolean trees, including trees with
 different counts. -/
theorem value_injective (k : ℕ) : Function.Injective (value k) := by
  intro x y hvalue
  have hcompact : (compact k x : ZMod (modulus k)) = compact k y := by
    simpa only [value_zmod] using
      congrArg (fun z : ℤ => (z : ZMod (modulus k))) hvalue
  have hobs := observe_eq_of_compact_residue_eq k hcompact
  have hc := compact_eq_of_observe_eq k hobs
  have hR : (modulus k : ℤ) ≠ 0 := by exact_mod_cast (modulus_pos k).ne'
  unfold value at hvalue
  rw [hc] at hvalue
  apply observe_count_injective k x y hobs
  exact_mod_cast (mul_left_cancel₀ hR (add_right_cancel hvalue))

end Erdos1Counterexample
