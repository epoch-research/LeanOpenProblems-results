import Submission.E66RowCells
import Submission.E66CohortCell
import Submission.E66CohortBounds

/-! # Physical cohort arithmetic for the actual one-end color in the key

This is the producer for `CellLaw`, not an additional separator hypothesis.
It applies the same `Factory.bad_tags` integer/grid injection as f106's
`bad_cell`. We also give the direct statement on that theorem's original
Boolean cells. No assumptions are needed about the data digits or other rows.
-/
noncomputable section
namespace E66RowTags
open E66Cohort E66Layout E66NearRow E66MixedBad Finset
open scoped E66NearRow

abbrev allowance {q : Requests} (F : Factory q) (b : ℕ) :=
  2*((2*q.exponent (F.birthTag b)).sqrt+1)-1

section
variable {q : Requests} (F : Factory q) {era rounds : ℕ → ℕ} {layout : ℕ → Layout}
  {active : ℕ → Finset Link} {extra : ℕ → Finset Slot} {chance : ℕ → ℕ → unitInterval}
local notation "P" => F.sitePlan era rounds layout active extra chance

theorem collision_iff_not_good (e : Link) (i j : ℕ) (X Y : ZMod (F.prime e.bits)) :
    ownCollision P e i j X Y ↔ ¬F.GoodRow false e.bits (row e) i (row e) j X Y := by
  classical
  have h : ¬ownCollision P e i j X Y ↔ F.GoodRow false e.bits (row e) i (row e) j X Y :=
    not_ownCollision_iff ..
  exact (not_not.symm.trans h.not)

/-- Direct specialization on the exact f106/f51 cells, including arbitrary
clippings. Both false-width (prefix) and true-width queries use the same
site's immutable nat color. -/
theorem original_cell {m : ℕ} [NeZero m] (c : Cell m) (e : Link) (h : 2*m ≤ (F.spec e.bits).Q)
    (he : row e < (F.spec e.bits).R) (T : Finset (ZMod m)) (X Y : ZMod (F.prime e.bits)) :
    (by classical exact ((c.clip T).filter fun u ↦ ownCollision P e (c.left u) (c.right u) X Y).card)
      ≤ allowance F e.bits := by
  classical
  simpa only [collision_iff_not_good] using F.bad_cell c false h he he T X Y

/-- Fixed-sum API on natural tags. The two `den_exact` rewrites produce the
single exact integer slope sum `offset+offset+g`; then, and only then, cast it
to the field and use the actual palette bound. -/
theorem native_cell (e : Link) {M : ℕ} (hM : M ≤ (F.spec e.bits).Q) (he : row e < (F.spec e.bits).R) :
    CellLaw P e M (allowance F e.bits) := by
  classical
  intro U l r fits distinct g hsum X Y
  let v := F.spec e.bits
  let A := (F.cohort e.bits).B + v.Q*row e
  have fit i (hi : i∈U) := And.intro ((fits i hi).1.trans_le hM) ((fits i hi).2.trans_le hM)
  have eqn i (hi : i∈U) : F.den e.bits (row e) (l i) + F.den e.bits (row e) (r i) = A+A+g := by
    rw [F.den_exact he (fit i hi).1,F.den_exact he (fit i hi).2,← hsum i hi]
    change A+l i+(A+r i)=_; omega
  have hh (i : ℕ) := collision_iff_not_good (era:=era) (rounds:=rounds) (layout:=layout)
    (active:=active) (extra:=extra) (chance:=chance) F e (l i) (r i) X Y
  simp_rw [hh]
  exact F.bad_tags false e.bits (row e) (row e) U l r fit distinct
    ((A+A+g : ℕ) : ZMod (F.prime e.bits)) X Y (fun i hi ↦ by rw [← Nat.cast_add,eqn i hi])

end
/-- Native defect / wide modulus. Birth precision can lag one round. Only
its *upper* bound by the current dyad precision plus one is needed here. -/
theorem allowance_ratio (F : Factory {}) {b s M : ℕ} (hb : F.birthTag b ≤ s+1) (hM : 2^s ≤ M) :
    (allowance F b : ℝ)/(M:ℝ) ≤ 10/(2:ℝ)^(s/4) := by
  let u := F.birthTag b
  have h := Factory.default_bad_bound u
  have hs : u-u/4 + s/4 ≤ s+1 := by dsimp only [u]; omega
  have hn : allowance F b * 2^(s/4) ≤ 10*M := calc
    _ ≤ (5*2^(u-u/4))*2^(s/4) := Nat.mul_le_mul_right _ h
    _ = 5*2^(u-u/4+s/4) := by rw [pow_add,mul_assoc]
    _ ≤ 5*2^(s+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
    _ ≤ 10*M := by rw [pow_succ]; omega
  have hm : 0<M := (pow_pos (by decide) _).trans_le hM
  exact (div_le_div_iff₀ (by exact_mod_cast hm) (by positivity)).mpr (by exact_mod_cast hn)

end E66RowTags
