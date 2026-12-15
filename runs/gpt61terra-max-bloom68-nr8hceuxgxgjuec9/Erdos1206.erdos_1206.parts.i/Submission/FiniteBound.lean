import Submission.Squarefree

/-!
# An unconditional finite upper bound for Sidon sets of cubes

The identity `1³ + 12³ = 9³ + 10³` forces a missing root in each of the
quadruples `k * {1,9,10,12}`.  For positive `k` coprime to `30`, these
quadruples are pairwise disjoint: all four coefficients divide `30²`.
For each complete block of length `360`, eight multipliers of this form
produce eight distinct missing roots.  Thus every Sidon subset `S` of the
cubes of `1, …, N` satisfies

    S.card + 8 * (N / 360) ≤ N.

The division is natural floor division.  This is an elementary upper bound,
not a resolution of the positive-density question.
-/

open Finset
open Erdos1206.SquarefreeReduction

namespace Erdos1206.FiniteBound

/-- The coefficients in the classical equal sum of two cubes. -/
def coefficients : Finset ℕ := {1, 9, 10, 12}

/-- The eight positive residue classes modulo 30 coprime to 30. -/
def residues : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

lemma coefficient_bounds {a : ℕ} (ha : a ∈ coefficients) : 1 ≤ a ∧ a ≤ 12 := by
  simp only [coefficients, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> omega

lemma coefficient_dvd_square {a : ℕ} (ha : a ∈ coefficients) : a ∣ 30 ^ 2 := by
  simp only [coefficients, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> norm_num

lemma residue_bounds {r : ℕ} (hr : r ∈ residues) : 1 ≤ r ∧ r < 30 := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma residue_coprime {r : ℕ} (hr : r ∈ residues) : Nat.Coprime r 30 := by
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The scaled equal-sums identity, valid for every natural multiplier. -/
lemma scaled_cubic_identity (k : ℕ) :
    k ^ 3 + (12 * k) ^ 3 = (9 * k) ^ 3 + (10 * k) ^ 3 := by
  ring

/-- A cube-Sidon root set omits a member of every positive scaled quadruple. -/
lemma quadruple_omission {A : Finset ℕ} (hA : CubeSidon A) {k : ℕ} (hk : 0 < k) :
    k ∉ A ∨ 9 * k ∉ A ∨ 10 * k ∉ A ∨ 12 * k ∉ A := by
  by_contra h
  simp only [not_or, not_not] at h
  have hcollision := hA k h.1 (12 * k) h.2.2.2 (9 * k) h.2.1
    (10 * k) h.2.2.1 (scaled_cubic_identity k)
  rcases hcollision with hcollision | hcollision <;> have := hcollision.1 <;> omega

/-- If two such scaled quadruples overlap, their coefficients and multipliers
are both equal.  Coprimality with `30²` eliminates the multipliers. -/
lemma scaled_quadruple_unique {a b k l : ℕ}
    (ha : a ∈ coefficients) (hb : b ∈ coefficients)
    (hk : Nat.Coprime k 30) (hl : Nat.Coprime l 30)
    (heq : a * k = b * l) : a = b ∧ k = l := by
  have hal : Nat.Coprime a l :=
    (hl.pow_right 2).symm.coprime_dvd_left (coefficient_dvd_square ha)
  have hbk : Nat.Coprime b k :=
    (hk.pow_right 2).symm.coprime_dvd_left (coefficient_dvd_square hb)
  have hab : a ∣ b := hal.dvd_of_dvd_mul_right (by
    rw [← heq]
    exact dvd_mul_right a k)
  have hba : b ∣ a := hbk.dvd_of_dvd_mul_right (by
    rw [heq]
    exact dvd_mul_right b l)
  have hab' : a = b := Nat.dvd_antisymm hab hba
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (coefficient_bounds ha).1 heq⟩

/-- Select the first omitted coefficient; the last coefficient is the fallback. -/
def chosenCoefficient (A : Finset ℕ) (k : ℕ) : ℕ :=
  if k ∉ A then 1 else if 9 * k ∉ A then 9 else if 10 * k ∉ A then 10 else 12

lemma chosenCoefficient_mem (A : Finset ℕ) (k : ℕ) :
    chosenCoefficient A k ∈ coefficients := by
  unfold chosenCoefficient
  split_ifs <;> simp [coefficients]

lemma chosenCoefficient_omitted {A : Finset ℕ} (hA : CubeSidon A) {k : ℕ} (hk : 0 < k) :
    chosenCoefficient A k * k ∉ A := by
  have hex := quadruple_omission hA hk
  unfold chosenCoefficient
  split_ifs with h1 h9 h10
  · rcases hex with h | h | h | h
    · exact (h h1).elim
    · exact (h h9).elim
    · exact (h h10).elim
    · exact h
  · exact h10
  · exact h9
  · simpa using h1

/-- The indices of the eight quadruples in each complete 360-block. -/
def indices (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N / 360)).product residues

/-- The multiplier indexed by a block and a residue. -/
def multiplier (p : ℕ × ℕ) : ℕ := 30 * p.1 + p.2

lemma indices_card (N : ℕ) : (indices N).card = 8 * (N / 360) := by
  have hr : residues.card = 8 := by decide
  simp [indices, hr, Nat.mul_comm]

lemma multiplier_properties {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ indices N) :
    0 < multiplier p ∧ Nat.Coprime (multiplier p) 30 ∧ 12 * multiplier p ≤ N := by
  have hj : p.1 < N / 360 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
  have hr : p.2 ∈ residues := (Finset.mem_product.mp hp).2
  have hrb := residue_bounds hr
  have hc : Nat.Coprime (multiplier p) 30 := by
    simpa [multiplier] using (residue_coprime hr)
  have hdiv := Nat.mul_div_le N 360
  refine ⟨?_, hc, ?_⟩ <;> dsimp [multiplier] <;> omega

/-- The block/residue encoding is injective on the index set. -/
lemma multiplier_injective_on {N : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ indices N) (hq : q ∈ indices N)
    (heq : multiplier p = multiplier q) : p = q := by
  have hp' := residue_bounds (Finset.mem_product.mp hp).2
  have hq' := residue_bounds (Finset.mem_product.mp hq).2
  dsimp [multiplier] at heq
  apply Prod.ext <;> omega

/-- The selected omitted root attached to an index. -/
def selectedRoot (A : Finset ℕ) (p : ℕ × ℕ) : ℕ :=
  chosenCoefficient A (multiplier p) * multiplier p

lemma selectedRoot_injective_on (N : ℕ) (A : Finset ℕ) :
    Set.InjOn (selectedRoot A) (indices N : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  have hp' := multiplier_properties hp
  have hq' := multiplier_properties hq
  have hu := scaled_quadruple_unique (chosenCoefficient_mem A (multiplier p))
    (chosenCoefficient_mem A (multiplier q)) hp'.2.1 hq'.2.1 heq
  exact multiplier_injective_on hp hq hu.2

lemma selectedRoot_missing {N : ℕ} {A : Finset ℕ} (hA : CubeSidon A)
    {p : ℕ × ℕ} (hp : p ∈ indices N) :
    selectedRoot A p ∈ (Finset.Icc 1 N) \ A := by
  have hprop := multiplier_properties hp
  have hc := coefficient_bounds (chosenCoefficient_mem A (multiplier p))
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · dsimp [selectedRoot]
    exact Nat.mul_pos hc.1 hprop.1
  · dsimp [selectedRoot]
    exact (Nat.mul_le_mul_right (multiplier p) hc.2).trans hprop.2.2
  · exact chosenCoefficient_omitted hA hprop.1

/-- At least eight roots are missing for every complete block of 360 roots. -/
theorem cubeSidon_card_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : CubeSidon A) :
    A.card + 8 * (N / 360) ≤ N := by
  have hmissing : (indices N).card ≤ ((Finset.Icc 1 N) \ A).card :=
    Finset.card_le_card_of_injOn (selectedRoot A)
      (fun _ hp => selectedRoot_missing hA hp) (selectedRoot_injective_on N A)
  rw [indices_card] at hmissing
  have hpartition := Finset.card_sdiff_add_card_eq_card hsub
  have hinterval : (Finset.Icc 1 N).card = N := by simp
  omega

/-- The unconditional finite upper bound in terms of the Sidon set of cubes. -/
theorem sidon_cubes_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    S.card + 8 * (N / 360) ≤ N := by
  have hroot := cubeSidon_card_bound (cubeRoots_subset (Finset.Icc 1 N) S)
    (cubeRoots_sidon hsub hS)
  simpa [cubeRoots_card_eq hsub] using hroot

/-- A floor-free form makes the asymptotic upper density `44/45` explicit. -/
theorem sidon_cubes_linear_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    45 * S.card ≤ 44 * N + 359 := by
  have h := sidon_cubes_card_bound hsub hS
  have hrem := Nat.mod_lt N (by decide : 0 < 360)
  have hdiv := Nat.div_add_mod N 360
  omega

/-- The same bound for the maximum size `M N` defined in `Squarefree`. -/
theorem max_cubeSidon_card_bound (N : ℕ) : M N + 8 * (N / 360) ≤ N := by
  obtain ⟨A, hsub, hA, hcard⟩ := M_attained N
  rw [← hcard]
  exact cubeSidon_card_bound hsub hA

#print axioms cubeSidon_card_bound
#print axioms sidon_cubes_card_bound
#print axioms sidon_cubes_linear_card_bound
#print axioms max_cubeSidon_card_bound

end Erdos1206.FiniteBound
