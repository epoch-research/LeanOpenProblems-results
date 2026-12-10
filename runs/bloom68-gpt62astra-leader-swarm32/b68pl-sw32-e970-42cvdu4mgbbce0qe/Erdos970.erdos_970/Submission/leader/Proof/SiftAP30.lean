import Submission.Proof.Deep18
import Submission.Proof.Deflate7

/-!
# A finite positive sieve on one residue class

The index of `n` is `(n - (x+1)) / q`. On a fixed class modulo `q` the
remainder is constant, so these indices recover `n` and lie in the integer
interval of length `h / q + 1` starting at zero. For `p ∤ q`, divisibility
of the recovered affine value by `p` is one forbidden phase for the index.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.SiftAP30
open Finset

/-- The survivors in `(x,x+h]`, in the indicated (not necessarily unit) class. -/
def apAvoid (x h q : ℕ) (r : ZMod q) (P : Finset ℕ) : Finset ℕ :=
  (Ioc x (x+h)).filter fun n ↦ (n : ZMod q) = r ∧ ∀ p ∈ P, ¬ p ∣ n

/-- Origin of the affine parametrization, using the remainder beyond `x+1`. -/
def origin (x q : ℕ) (r : ZMod q) : ℕ :=
  x + 1 + (r - ((x+1 : ℕ) : ZMod q)).val

/-- The quotient index; in particular no integer division with negative dividend is used. -/
def idx (x q n : ℕ) : ℕ := (n - (x+1)) / q

theorem reconstruct {x q n : ℕ} {r : ZMod q} (hx : x < n) (hn : (n : ZMod q) = r) :
    n = origin x q r + q * idx x q n := by
  have hz : ((n - (x+1) : ℕ) : ZMod q) = r - ((x+1 : ℕ) : ZMod q) := by
    rw [Nat.cast_sub (by omega : x+1 ≤ n), hn]
  have hrem := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hrem
  unfold origin idx
  rw [← hrem, Nat.add_assoc, Nat.mod_add_div]
  omega

/-- `-a/q` modulo `p`, lifted to an integer. Only used at primes not dividing `q`. -/
def phase (a q p : ℕ) : ℤ := ZMod.cast (-(a : ZMod p) * (q : ZMod p)⁻¹)

theorem dvd_affine_iff (a q i p : ℕ) (hp : p.Prime) (hpq : ¬ p ∣ q) :
    p ∣ a + q*i ↔ (i : ℤ) ≡ phase a q p [ZMOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hq : (q : ZMod p) ≠ 0 := fun h ↦ hpq ((ZMod.natCast_eq_zero_iff q p).mp h)
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.natCast_eq_zero_iff, phase,
    ZMod.intCast_zmod_cast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
    ← div_eq_mul_inv, eq_div_iff hq, eq_neg_iff_add_eq_zero, mul_comm (i : ZMod p), add_comm]

/-- Injection of the AP survivors into the phased sieve on `Ico 0 (h/q+1)` in `ℤ`. -/
theorem affine_lift (x h q : ℕ) (r : ZMod q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ q) :
    (apAvoid x h q r P).card ≤
      (Brun18.Deep.avoid 0 (h/q+1) P (phase (origin x q r) q)).card := by
  classical
  apply card_le_card_of_injOn (fun n ↦ (idx x q n : ℤ))
  · intro n hn
    obtain ⟨hin, hr, hgood⟩ := mem_filter.mp hn
    obtain ⟨hx, hy⟩ := mem_Ioc.mp hin
    have hi : idx x q n ≤ h / q := Nat.div_le_div_right (by omega : n - (x+1) ≤ h)
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨Int.natCast_nonneg _, ?_⟩, ?_⟩
    · rw [zero_add]
      exact Int.ofNat_lt.mpr (Nat.lt_succ_of_le hi)
    · intro p hp hhit
      apply hgood p hp
      rw [reconstruct hx hr]
      exact (dvd_affine_iff _ _ _ _ (hP p hp).1 (hP p hp).2).mpr hhit
  · intro n hn m hm heq
    have he : idx x q n = idx x q m := Int.ofNat_inj.mp heq
    obtain ⟨hin, hr, _⟩ := mem_filter.mp hn
    obtain ⟨him, hs, _⟩ := mem_filter.mp hm
    exact (reconstruct (mem_Ioc.mp hin).1 hr).trans
      ((congrArg (fun i ↦ origin x q r + q*i) he).trans (reconstruct (mem_Ioc.mp him).1 hs).symm)

/-- The zero-depth specialization of the interval sieve, before absorbing the extra index. -/
theorem upper_length {x h q b : ℕ} (r : ZMod q) (P : Finset ℕ) (hb : 2 ≤ b)
    (hP : ∀ p ∈ P, p.Prime ∧ (¬ p ∣ q) ∧ p ≤ b) (hdeep : b^256 ≤ h/q+1) :
    ((apAvoid x h q r P).card : ℝ) ≤
      2 * ((h/q+1 : ℕ) : ℝ) * ∏ p ∈ P, (1 - 1/(p : ℝ)) := by
  let H := h/q+1
  let rs := phase (origin x q r) q
  have e := (abs_le.mp (Brun18.Deep.exponential 0 H b 0 P rs hb
    (fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2.2⟩) hdeep)).2
  simp only [pow_zero, div_one] at e
  calc
    ((apAvoid x h q r P).card : ℝ) ≤ ((Brun18.Deep.avoid 0 H P rs).card : ℝ) :=
      Nat.cast_le.mpr (affine_lift x h q r P fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2.1⟩)
    _ ≤ 2 * (H : ℝ) * Brun18.vol P Brun18.recp := by linarith only [e]
    _ = _ := by simp only [H, Brun18.vol, Brun18.recp, one_div]

private theorem product_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ ∏ p ∈ P, (1 - 1/(p : ℝ)) := by
  apply prod_nonneg
  intro p hp
  apply sub_nonneg.mpr
  exact (div_le_one (Nat.cast_pos.mpr (hP p hp).pos)).mpr (by exact_mod_cast (hP p hp).one_le)

/-- Positive upper sieve on an arbitrary residue class, with constant `4`. -/
theorem upper_four {x h q b : ℕ} (r : ZMod q) (P : Finset ℕ)
    (hq : 0 < q) (hqh : q ≤ h) (hb : 2 ≤ b)
    (hP : ∀ p ∈ P, p.Prime ∧ (¬ p ∣ q) ∧ p ≤ b) (hdeep : b^256 ≤ h/q) :
    ((apAvoid x h q r P).card : ℝ) ≤ 4 * (h : ℝ)/q * ∏ p ∈ P, (1 - 1/(p : ℝ)) := by
  refine (upper_length r P hb hP (hdeep.trans (Nat.le_succ _))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (product_nonneg P fun p hp ↦ (hP p hp).1)
  have h1 : (1 : ℝ) ≤ (h : ℝ)/q := (one_le_div (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr hqh)
  have hfl : ((h/q : ℕ) : ℝ) ≤ (h : ℝ)/q := Nat.cast_div_le
  rw [Nat.cast_add, Nat.cast_one, mul_div_assoc]
  linarith only [h1, hfl]

/-- The stated constant-`12` upper bound, using natural division in the depth hypothesis. -/
theorem upper {x h q b : ℕ} (r : ZMod q) (P : Finset ℕ)
    (hq : 0 < q) (hqh : q ≤ h) (hb : 2 ≤ b)
    (hP : ∀ p ∈ P, p.Prime ∧ (¬ p ∣ q) ∧ p ≤ b) (hdeep : b^256 ≤ h/q) :
    ((apAvoid x h q r P).card : ℝ) ≤ 12 * (h : ℝ)/q * ∏ p ∈ P, (1 - 1/(p : ℝ)) := by
  refine (upper_four r P hq hqh hb hP hdeep).trans ?_
  apply mul_le_mul_of_nonneg_right _ (product_nonneg P fun p hp ↦ (hP p hp).1)
  gcongr
  norm_num

/-- Equivalent real-quotient version of `upper`; no floor conversion is required of the caller. -/
theorem upper_real {x h q b : ℕ} (r : ZMod q) (P : Finset ℕ)
    (hq : 0 < q) (hqh : q ≤ h) (hb : 2 ≤ b)
    (hP : ∀ p ∈ P, p.Prime ∧ (¬ p ∣ q) ∧ p ≤ b) (hdeep : (b : ℝ)^256 ≤ (h : ℝ)/q) :
    ((apAvoid x h q r P).card : ℝ) ≤ 12 * (h : ℝ)/q * ∏ p ∈ P, (1 - 1/(p : ℝ)) := by
  apply upper r P hq hqh hb hP
  apply (Nat.le_div_iff_mul_le hq).mpr
  exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hq)).mp hdeep

end Erdos970.SiftAP30
