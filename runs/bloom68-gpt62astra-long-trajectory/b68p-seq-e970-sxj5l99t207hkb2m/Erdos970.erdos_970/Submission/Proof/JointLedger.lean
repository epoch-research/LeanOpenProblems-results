import Submission.Proof.JointCube
import Submission.Proof.JointFar

/-! # Paying for the original owners on a cube-root seed

Count incidences on the actual integer interval. Even if the numerical
cube-to-square band contains absent labels, each site needs a hit from an
*original* prime to avoid being counted as a hole. Only the first hit is
useful, and extra hits are charged with arbitrary multiplicity.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Joint
open Finset Real Filter
noncomputable section

def seed (x : ℕ) (a : ℤ) : Finset ℤ := liv (Pressure.cube ((x:ℝ)^2)) 1 a (x^2)
def middle (x : ℕ) : Finset ℕ := Pressure.band ((x:ℝ)^2)
def used (x n : ℕ) : Finset ℕ := (middle x).filter (· ∈ n.primeFactors)
def row (x : ℕ) (a : ℤ) (p : ℕ) : ℝ := ((seed x a).filter fun j => p ∣ j.natAbs).card

def hits (x n : ℕ) (j : ℤ) : ℕ :=
  ((used x n).filter (· ∣ j.natAbs)).card + ((farSet x n).filter (· ∣ j.natAbs)).card

def extra (x n : ℕ) (a : ℤ) : ℕ := ∑ j ∈ seed x a, (hits x n j - 1)

def holes (x n : ℕ) (a : ℤ) : Finset ℤ := (seed x a).filter (fun j => hits x n j = 0)

def midLoss (x n : ℕ) (a : ℤ) (p : ℕ) : ℝ :=
  cap ((x:ℝ)^2) p - (if p ∈ n.primeFactors then row x a p else 0)

def farLoss (x : ℕ) (a : ℤ) (p : ℕ) : ℝ := farCap x p - row x a p

def bill (x n : ℕ) (a : ℤ) (depth : ℕ) : ℝ :=
  deeper (x^2) a depth + (∑ p ∈ middle x, midLoss x n a p) +
    (∑ p ∈ farSet x n, farLoss x a p) + extra x n a

theorem row_eq (x : ℕ) (a : ℤ) (p : ℕ) : row x a p =
    ((liv (Pressure.cube ((x:ℝ)^2)) p a (x^2)).card : ℝ) := by
  unfold row seed liv
  congr 2; ext j
  simp only [mem_filter, one_dvd, true_and]; tauto

/-- All row costs in the bill are nonnegative. In particular unused labels
pay the *entire* mid-band cap, not a cost based on a chosen light residue. -/
theorem midLoss_nonneg {x n p : ℕ} (hx : 1 < x) (hp : p ∈ middle x) (a : ℤ) :
    0 ≤ midLoss x n a p := by
  have hm : 1 < x^2 := one_lt_pow₀ hx (by decide)
  have hpm : p ∈ Pressure.band (↑(x^2 : ℕ)) := by simpa only [Nat.cast_pow, middle] using hp
  have hle := cap_cube_row hm hpm a
  rw [Nat.cast_pow, ← row_eq] at hle
  apply sub_nonneg.mpr; split_ifs
  · exact hle
  · exact (Nat.cast_nonneg _).trans hle

theorem farLoss_nonneg {x n p : ℕ} (hx : 1 < x) (hp : p ∈ farSet x n) (a : ℤ) :
    0 ≤ farLoss x a p := sub_nonneg.mpr ((row_eq ..).trans_le (far_cube_row hx hp a))

private theorem count_rows (s : Finset ℕ) (v : Finset ℤ) :
    (∑ p ∈ s, (v.filter fun j => p ∣ j.natAbs).card) =
      ∑ j ∈ v, (s.filter (· ∣ j.natAbs)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := v) (fun (p : ℕ) (j : ℤ) => p ∣ j.natAbs)

theorem exact_charge (x n : ℕ) (a : ℤ) :
    (extra x n a : ℝ) + (seed x a).card = (holes x n a).card +
      ((∑ p ∈ used x n, row x a p) + ∑ p ∈ farSet x n, row x a p) := by
  suffices h : extra x n a + (seed x a).card = (holes x n a).card +
      ((∑ p ∈ used x n, ((seed x a).filter fun j => p ∣ j.natAbs).card) +
       (∑ p ∈ farSet x n, ((seed x a).filter fun j => p ∣ j.natAbs).card)) by
    unfold row; exact_mod_cast h
  rw [count_rows (used x n), count_rows (farSet x n), ← sum_add_distrib]
  unfold extra holes
  rw [card_filter, card_eq_sum_ones (seed x a), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  change hits x n j - 1 + _ = (if hits x n j = 0 then _ else 0) + hits x n j
  split_ifs <;> omega

/-- A zero bill of forced hits at a seed site means a real uncovered site,
not just failure to match the additionally completed primes. -/
theorem holes_eq_empty {x n : ℕ} {a : ℤ} (hn : 0 < n) (h : Sharp.Covered n a (x^2)) :
    holes x n a = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hs, hz⟩ := mem_filter.mp hj
  obtain ⟨hI, _, hsieve⟩ := mem_filter.mp hs
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
  have ht : ((j - a).toNat : ℤ) = j - a := Int.toNat_of_nonneg (by omega)
  have hh := h (j-a).toNat (by omega)
  rw [ht, add_sub_cancel] at hh
  obtain ⟨p, hp, hdiv, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hpS := hp.mem_primeFactors hpn hn.ne'
  unfold hits at hz
  by_cases hp₁ : p ≤ x
  · have hpz : ((x : ℝ)^2)^(1/3 : ℝ) < p := by
      by_contra! hcut
      exact hsieve p (Nat.mem_primesLE.mpr ⟨Nat.le_floor hcut, hp⟩) hdiv
    have hpm : p ∈ middle x := by
      refine mem_edgeChildren.mpr ⟨hp, hpz, ?_⟩
      rw [← sqrt_eq_rpow, sqrt_sq x.cast_nonneg]; exact_mod_cast hp₁
    have hc : 0 < ((used x n).filter (· ∣ j.natAbs)).card := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hpm, hpS⟩,hdiv⟩⟩
    omega
  · have hc : 0 < ((farSet x n).filter (· ∣ j.natAbs)).card := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hpS, lt_of_not_ge hp₁⟩,hdiv⟩⟩
    omega

/-- Exact balance, including for an interval with holes in its seed. -/
theorem bill_eq (x n : ℕ) (a : ℤ) (depth : ℕ) :
    bill x n a depth + (seed x a).card = deeper (x^2) a depth +
      (∑ p ∈ middle x, cap ((x:ℝ)^2) p) + (∑ p ∈ farSet x n, farCap x p) + (holes x n a).card := by
  have hc := exact_charge x n a
  unfold bill midLoss farLoss
  simp only [sum_sub_distrib, ← sum_filter] at ⊢
  unfold used at hc
  linarith only [hc]

/-- This one price covers absent labels, slack at present labels, deeper
savings and arbitrary multiple hits. Only *surviving* holes are counted. -/
theorem joint_budget : ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ) (a : ℤ) (d : ℕ),
    (farSet x n).card ≤ x → bill x n a d ≤ (holes x n a).card +
      8 * secondaryUnit ((x:ℝ)^2) * (log (max 1 (((farSet x n).card : ℝ) * log x / x)) + C) := by
  obtain ⟨C,h⟩ := cube_budget
  refine ⟨(log 4+134)+C/8, ?_⟩
  filter_upwards [(tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0)).eventually h,
    eventually_gt_atTop (1:ℕ)] with x hb hx n a d hn
  have hh := hb a d
  rw [Nat.cast_pow] at hh
  change _ + (∑ p ∈ middle x, cap ((x:ℝ)^2) p) ≤ ((seed x a).card : ℝ) + _ at hh
  have hf := farSet_budget (n := n) hx hn
  linarith only [bill_eq x n a d, hh, hf]

end
end Erdos970.Research.Brun.Edge.Buffer.Joint
