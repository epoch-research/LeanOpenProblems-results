import Submission.ListDef
import Submission.Col

/-!
# Discrepancy as an interval count

The progression consists of `rem u m + m*j` for `j` in a (possibly empty)
initial interval of the positive integers.  We reuse `col_factor` with no
sifting, applying it also to the joint congruence modulo `m*p`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.Four
open Finset

private lemma factor (x : ℝ) (a : ℤ) (m p : ℕ) (hm : 0 < m) :
    countMod x a (m*p) = countMod ((x - rem a m)/m) (shift a m) p := by
  simpa [col, countMod, clean] using col_factor x a m p 0 hm (by simp)

/-- The natural floor gives length zero when the shifted endpoint is negative. -/
def len (x : ℝ) (u : ℤ) (m : ℕ) : ℕ := ⌊(x - rem u m)/m⌋₊

private lemma count_len (x : ℝ) (u : ℤ) (m : ℕ) (hm : 0 < m) :
    countMod x u m = (len x u m : ℝ) := by
  simpa [len, countMod, ColAux.card_seg] using factor x u m 1 hm

private lemma count_joint (x : ℝ) (u a : ℤ) {m p b : ℕ} (hc : m.Coprime p)
    (ha : (a : ZMod m) = u) (ha' : (a : ZMod p) = b) (hb : b < p) :
    (((seg x).filter fun n : ℕ ↦ (m:ℤ) ∣ (n:ℤ) - u ∧ n % p = b).card:ℝ) =
      countMod x a (m*p) := by
  have hcop (t : ℤ) : ((m*p : ℕ):ℤ) ∣ t ↔ (m:ℤ) ∣ t ∧ (p:ℤ) ∣ t := by
    simp only [Int.natCast_dvd]
    exact ⟨fun h ↦ ⟨(dvd_mul_right m p).trans h, (dvd_mul_left p m).trans h⟩,
      fun h ↦ hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  unfold countMod
  apply congrArg (fun s : Finset ℕ ↦ (s.card:ℝ))
  ext n
  simp only [mem_filter, hcop, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    Int.cast_natCast, sub_eq_zero, ha, ha', ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb]

/-- `d` is the index residue solving `m*d + rem u m = b` modulo `p`. -/
lemma disc_eq (x : ℝ) (u : ℤ) {m p b : ℕ} (hm : 0 < m) (hc : m.Coprime p)
    (hb : b < p) (d : ℤ) (hd : (rem u m : ZMod p) + m * (d : ZMod p) = b) :
    disc x u m p b = countMod (len x u m) d p - (len x u m : ℝ)/p := by
  let a := rem u m + m * d
  have ham : (a : ZMod m) = u := by simp [a, rem]
  have hap : (a : ZMod p) = b := by simpa [a] using hd
  have ha : -a = -u + m * (shift u m - d) := by dsimp [a, rem]; ring
  have hm' : (m : ℤ) ≠ 0 := (Int.natCast_pos.mpr hm).ne'
  have hshift : shift a m = d := by
    rw [shift, ha, Int.add_mul_ediv_left _ _ hm', shift]
    ring
  have hrem : rem a m = rem u m := by rw [rem, hshift]; dsimp [a]; ring
  rw [disc, count_len x u m hm, count_joint x u a hc ham hap hb, factor x a m p hm,
    hrem, hshift]
  simp only [countMod, seg, Nat.floor_natCast, len]

/-- Solve the index congruence using the inverse of the step. -/
lemma disc_residue (x : ℝ) (u : ℤ) {m p b : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hc : ¬p ∣ m) (hb : b < p) : disc x u m p b =
      countMod (len x u m) (((m:ZMod p)⁻¹ * (b - (rem u m:ZMod p))).val:ℤ) p -
        (len x u m : ℝ)/p := by
  have hp : p.Prime := Fact.out
  apply disc_eq x u hm (hp.coprime_iff_not_dvd.mpr hc).symm hb
  have hm0 : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp hc
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hm0]
  ring

lemma disc_bound (x : ℝ) (u : ℤ) {m p b : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hc : ¬p ∣ m) (hb : b < p) : |disc x u m p b| ≤ 1 := by
  have hp : p.Prime := Fact.out
  rw [disc_residue x u hm hc hb]
  exact count_mod_bound (Nat.cast_nonneg _) _ _ hp.pos

end E970.Zip.Four
