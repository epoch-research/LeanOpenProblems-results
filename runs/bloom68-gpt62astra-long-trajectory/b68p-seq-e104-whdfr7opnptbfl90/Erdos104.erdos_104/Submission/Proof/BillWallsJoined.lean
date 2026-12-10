import Submission.Proof.BillWallsSeed
import Submission.Proof.BillWallsSaving
import Submission.Proof.MixedJoinReady

/-! # Optional join on an actual PhysicalSeed result
Core BillWalls accepts the caller's OP and seed envelope. Here those are
discharged with the independently built mixed and physical front ends.
The seed exponent is chosen once. Its possibly enormous price and row
degree are paid **after** that choice but **before** the instance. -/
namespace BillWalls.Seed
noncomputable section
open Audit104 Audit104.PhysicalSeed Audit104.MatchedSlice Audit104.SpanWall Audit104.Nonstationary
open HeightCalibrate HeightCalibrate.Physical Module
open scoped Classical Audit104.MatchedSlice Audit104.JetDeform Audit104.SliceLine

/-- Price a fixed coefficient at a strictly smaller exponent. -/
theorem absorb (A : ℝ) {u v c : ℝ} (uv : u < v) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, A*(n:ℝ)^u ≤ c*(n:ℝ)^v := by
  obtain ⟨N,hn⟩ := eventually_price A (sub_pos.mpr uv) hc
  refine ⟨max 1 N,?_⟩; intro n big
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left ..).trans big))
  have h := mul_le_mul_of_nonneg_right (hn n ((le_max_right ..).trans big)).le (Real.rpow_nonneg np.le v)
  rwa [mul_assoc,← Real.rpow_add np,show -(v-u)+v = u by ring] at h

theorem choose_depth : ∃ r : ℕ, 0 < r ∧ 2*(r:ℝ)⁻¹ < gamma := by
  obtain ⟨r,h⟩ := exists_nat_gt (2/gamma)
  have rp : 0 < (r:ℝ) := (div_pos (by norm_num) gamma_pos).trans h
  exact ⟨r,Nat.cast_pos.mp rp,(div_lt_iff₀ rp).mpr (by linarith only [(div_lt_iff₀ gamma_pos).mp h])⟩

/-- No large synchronized `Result` at a fixed sufficiently deep seed exponent.
There is no assumed layer, seed basis, independent mark, or pre-applied wall
count. The integer row price is constant because `r` has already been fixed. -/
theorem excluded {B r : ℕ} (hB : 0 < B) (deep : 2*(r:ℝ)⁻¹ < gamma) : ∃ M : ℕ,
    ∀ {scale : ℝ} {W : Located scale} {A : Parent W.slots B} {o : W.table.sites} {δ : Derivation ℚ ℂ ℂ},
    M ≤ W.table.pins.card → (∀ z, δ z = complexVelocity W.jet.D z) → Result W A o r δ → False := by
  obtain ⟨_,_,setup⟩ := retained_setup.{0,0,0}
  obtain ⟨P,_,_,_,s⟩ := setup hB MixedJoin.tail.{0,0}
  obtain ⟨H,lower⟩ := s.power_obstruction hB
  obtain ⟨U,upper⟩ := absorb ((weight r:ℝ)*seedPrice B r^2*heightCost B) deep (half_pos P.seed_pos)
  refine ⟨max H U,?_⟩; intro scale W A o δ hn extD Z
  obtain ⟨b,hb⟩ := basis Z
  have g := Z.coords.good Z.model
  have lo := lower Z.calibration g (by simpa only [Slotted.ambient] using (le_max_left H U).trans hn)
    (MixedJoin.of_calibrated Z.calibration g) (Z.ordinaryJet Z.calibration.keep_sub) (sync Z extD) b
  rw [Slotted.ambient] at lo
  exact (not_le_of_gt lo) (hb.trans ((envelope_rate Z).trans (mul_le_mul_of_nonneg_right
    (upper _ ((le_max_right ..).trans hn)) Z.calibration.positive.le)))

/-- An integration corollary about the repository's *template* predicate,
not a change to either problem statement or to the physical front end. -/
theorem no_dense_templates : ¬ Patterns.DenseCollapsingTemplates := by
  intro dense
  obtain ⟨_,_,B,hB,front⟩ := physical_front_end dense
  obtain ⟨r,hr,deep⟩ := choose_depth
  obtain ⟨M,no⟩ := excluded hB deep
  obtain ⟨W,hn,_,A,_,_,o,_,δ,extD,models⟩ := front M 1 zero_lt_one
  obtain ⟨Z⟩ := models r hr
  exact no hn extD Z

end
end BillWalls.Seed
