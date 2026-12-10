import Submission.Proof.Keys18
import Submission.Proof.SignedRow15
import Submission.Proof.RightFace13

/-!
# Geometry of the signed Row15 chart in Keys18

The row given to a test is *relative* to the left endpoint. For physical
multiples on `[a,a+Y)` both the CRT anchor and the relative forbidden
label are `-a`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Physical18
open Finset Filter Brun18.DelMeso
open scoped Classical
noncomputable section

/-- The signed first physical point. `first` itself is its quotient by `q`. -/
theorem first_mul (a : ℤ) (q : ℕ) :
    Row15.first a q * (q : ℤ) = a + Keys.rep (-a) q := by
  rw [Row15.first, Rat.ceil_intCast_div_natCast, neg_mul]
  unfold Keys.rep
  linarith [Int.emod_add_mul_ediv (-a) q]

theorem base_first (a : ℤ) {q : ℕ} (hq : 0 < q) :
    (Keys.base (-a) q : ℤ) = Row15.first a q * q - a := by
  rw [Keys.cast_base _ hq, first_mul]; abel

theorem chart_eq (a : ℤ) {q : ℕ} (hq : 0 < q) (j : ℕ) :
    Keys.chart a 0 q j = (Row15.first a q + j) * q := by
  unfold Keys.chart
  rw [zero_sub, Nat.cast_add, Nat.cast_mul, base_first a hq]; ring

/-- Exact number of slots, including endpoint rounding; no large-window assumption. -/
theorem size_eq_length (a : ℤ) (Y : ℕ) {q : ℕ} (hq : 0 < q) :
    Row15.size a Y q = Keys.length (-a) Y q := by
  calc
    _ = ((Ico a (a+Y)).filter fun x ↦ (q : ℤ) ∣ x).card := by
      simpa [Row15.Z, Row15.avoid] using
        (Row15.window_eq a Y q hq ∅ (by simp)).symm
    _ = _ := by simpa [Keys.sites, Int.modEq_zero_iff_dvd] using (Keys.actual_length a 0 Y hq).symm

/-- A residue test on the relative natural coordinate table supplied to `Keys.Test`. -/
def rowHit (b : ℤ) (row : ℕ → ℕ) (j p : ℕ) : Prop :=
  (row j : ZMod p) = (b : ZMod p)

theorem slotHit_iff_modEq (a : ℤ) {q p M : ℕ} (hq : 0 < q) (j : ℕ)
    (hp : p.Prime) (hnd : ¬p ∣ q) (hpM : p ∣ M) :
    Row15.slotHit a q j p ↔ (Keys.trueRow (-a) M q j : ℤ) ≡ -a [ZMOD p] := by
  rw [Row15.slot_phase a q j p hp hnd, Keys.label_iff (-a) (-a) hpM,
    Keys.cast_base _ hq, Keys.rep, Int.modEq_iff_dvd]
  rw [show -a - ((-a) % (q:ℤ) + (q:ℤ) * j) = -(a + (-a) % (q:ℤ) + (q:ℤ) * j) by ring, dvd_neg]

theorem slotHit_iff (a : ℤ) {q p M : ℕ} (hq : 0 < q) (j : ℕ)
    (hp : p.Prime) (hnd : ¬p ∣ q) (hpM : p ∣ M) :
    Row15.slotHit a q j p ↔ rowHit (-a) (Keys.trueRow (-a) M q) j p := by
  refine (slotHit_iff_modEq a hq j hp hnd hpM).trans ?_
  simpa only [rowHit, Int.cast_natCast] using
    (ZMod.intCast_eq_intCast_iff (Keys.trueRow (-a) M q j) (-a) p).symm

/-- All and only the per-coordinate hypotheses used in transferring the test. -/
def Controls (P : Finset ℕ) (q M : ℕ) : Prop := ∀ p∈P, p.Prime ∧ (¬ p ∣ q) ∧ p ∣ M

theorem avoid_rowHit (b : ℤ) (P : Finset ℕ) (n : ℕ) (row : ℕ → ℕ) :
    Row15.avoid (rowHit b row) P n = Keys.core P (fun _ ↦ b) n row := by
  apply filter_congr; intro j _; rfl

theorem avoid_eq_core (a : ℤ) {q M : ℕ} (hq : 0 < q) (P : Finset ℕ) (n : ℕ)
    (hP : Controls P q M) :
    Row15.avoid (Row15.slotHit a q) P n = Keys.core P (fun _ ↦ -a) n (Keys.trueRow (-a) M q) := by
  rw [← avoid_rowHit]
  apply filter_congr; intro j _
  exact forall_congr' fun p ↦ forall_congr' fun hp ↦
    not_congr (slotHit_iff a hq j (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2)

/-- Evaluate any cardinality test (in particular F0) on the actual child digit. -/
def coreTest (a : ℤ) (P : Finset ℕ) (B : ℕ → ℕ → Prop) : Keys.Test :=
  fun n row ↦ B n (Keys.core P (fun _ ↦ -a) n row).card

theorem catalog_core_iff (a : ℤ) (Y M : ℕ) {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (P : Finset ℕ) (B : ℕ → ℕ → Prop) (hP : Controls P (m*Q) M) :
    Keys.digit (-a) m Q ∈ Keys.catalog (coreTest a P B) M Q (Keys.key (-a) Y M m) ↔
      let n := Row15.size a Y (m*Q)
      B n (Row15.avoid (Row15.slotHit a (m*Q)) P n).card := by
  rw [Keys.catalog_iff _ (-a) Y M hm hQ]; dsimp only [coreTest]
  rw [← size_eq_length a Y (Nat.mul_pos hm hQ), avoid_eq_core a (Nat.mul_pos hm hQ) P _ hP]

end
end Erdos970.Physical18
