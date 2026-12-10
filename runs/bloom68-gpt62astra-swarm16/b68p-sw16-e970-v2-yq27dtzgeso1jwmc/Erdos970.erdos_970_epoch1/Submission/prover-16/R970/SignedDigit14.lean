import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.PrimeFin

/-! # Literal residues of a signed translate

`digit z n` is p10's *natural* label, not `z.toNat % n`. The positivity
hypothesis on a full modulus is essential: `ZMod 0` is the integers, where
`.val` is `natAbs`. The only arithmetic input to the endpoint CRT field beyond
positive moduli is disjointness of the original parent and the tested core.
-/
namespace Erdos970.SignedDigit14

abbrev digit (z : ℤ) (n : ℕ) : ℕ := (z : ZMod n).val

theorem digit_lt (z : ℤ) {n : ℕ} (hn : 0 < n) : digit z n < n := by
  let : NeZero n := ⟨hn.ne'⟩
  exact ZMod.val_lt _

/-- Restrict the actual natural representative at `n`, not an independently
chosen CRT lift. No coprimality, primality or squarefreeness is needed. -/
theorem cast_of_dvd (z : ℤ) {n q : ℕ} (hn : 0 < n) (hq : q ∣ n) :
    (digit z n : ZMod q) = (z : ZMod q) := by
  let : NeZero n := ⟨hn.ne'⟩
  exact (ZMod.natCast_val (R := ZMod q) (z : ZMod n)).trans (ZMod.cast_intCast hq z)

theorem cast_self (z : ℤ) {q : ℕ} (hq : 0 < q) : (digit z q : ZMod q) = (z : ZMod q) :=
  cast_of_dvd z hq dvd_rfl

theorem modEq_of_dvd (z : ℤ) {n q : ℕ} (hn : 0 < n) (hq : q ∣ n) :
    digit z n ≡ digit z q [MOD q] :=
  (ZMod.natCast_eq_natCast_iff ..).mp ((cast_of_dvd z hn hq).trans
    (cast_self z (Nat.pos_of_dvd_of_pos hq hn)).symm)

/-- Prefix consistency for geometry using the canonical natural row at `m`.
Use `n := m*h` and `h := dvd_mul_right m _`. -/
theorem intModEq_of_dvd (z : ℤ) {n m : ℕ} (hn : 0 < n) (h : m ∣ n) :
    (digit z n : ℤ) ≡ (digit z m : ℤ) [ZMOD (m : ℤ)] :=
  Int.natCast_modEq_iff.mpr (modEq_of_dvd z hn h)

/-- The same prefix with the raw integer `z` as signed row. -/
theorem intModEq_signed (z : ℤ) {n m : ℕ} (hn : 0 < n) (h : m ∣ n) :
    (digit z n : ℤ) ≡ z [ZMOD (m : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  simpa only [Int.cast_natCast] using cast_of_dvd z hn h

/-- The arithmetic content of the `.crt` field at *any* positive parent and
any positive core (even `h=1`). It also works if `h` is not squarefree. -/
theorem crt (z : ℤ) {d h : ℕ} (hd : 0 < d) (hh : 0 < h) (cop : d.Coprime h) :
    d.Coprime h ∧ digit z (d*h) ≡ digit z d [MOD d] ∧
      ∀ p ∈ h.primeFactors, digit z (d*h) ≡ digit z p [MOD p] :=
  ⟨cop, modEq_of_dvd z (Nat.mul_pos hd hh) (dvd_mul_right ..), fun _ hp ↦
    modEq_of_dvd z (Nat.mul_pos hd hh) ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left ..))⟩

/-- Uniform field constructor, accepting the genuine leaf coprimality rather
than a CRT class, residue equality, or any modular projection. -/
theorem crt_column {γ : Type*} {G : Finset γ} {d : γ → ℕ} (z : ℤ) {h : ℕ}
    (hd : ∀ g ∈ G, 0 < d g) (hh : Squarefree h) (cop : ∀ g ∈ G, (d g).Coprime h) :
    ∀ g ∈ G, (d g).Coprime h ∧ digit z (d g*h) ≡ digit z (d g) [MOD d g] ∧
      ∀ p ∈ h.primeFactors, digit z (d g*h) ≡ digit z p [MOD p] :=
  fun g hg ↦ crt z (hd g hg) hh.ne_zero.bot_lt (cop g hg)

end Erdos970.SignedDigit14
