import Submission.E773.GramAngleSelect
import Submission.E773.WeylSlice

/-!
# Geometry of the four-slot physical gate

Every integer line section used in the Weyl estimate is an interval: the ambient
box and all four gate tests cut out affine strips. On a signed spin from the
prime band, the norm identity also puts the gate in a box of radius `8 * R`
when `N = short l * R`.
-/

namespace E773.GramPhys22

open Finset

/-- Keep precisely the points in the summation box for which all four physical
slots lie in the positive support interval. -/
def gate (N : ℕ) (ori : Ang) : Finset Ang :=
  ((box N) ×ˢ (box N)).filter fun w =>
    L₁ ori w ∈ pos N ∧ L₂ ori w ∈ pos N ∧ L₃ ori w ∈ pos N ∧ L₄ ori w ∈ pos N

@[simp] theorem mem_gate {N : ℕ} {ori w : Ang} : w ∈ gate N ori ↔
    (w.1 ∈ box N ∧ w.2 ∈ box N) ∧
      L₁ ori w ∈ pos N ∧ L₂ ori w ∈ pos N ∧ L₃ ori w ∈ pos N ∧ L₄ ori w ∈ pos N := by
  simp only [gate, mem_filter, mem_product]

/-- Finite, order-connected fibers give the Weyl slicing hypothesis. The
reversed interval `[1, 0]` represents an empty fiber. -/
theorem sliceIntervals_of_ordConnected {S : Finset Ang}
    (h : ∀ (d : Weyl25.Dir) (t : ℤ), Set.OrdConnected {n : ℤ | d.pt t n ∈ S}) :
    Weyl25.sliceIntervals S := by
  intro d t
  let s : Set ℤ := {n | d.pt t n ∈ S}
  have hinj : Function.Injective (d.pt t) := fun a b hab => by
    simpa only [Weyl25.Dir.param_pt] using congrArg d.param hab
  have hf : s.Finite := Set.Finite.preimage hinj.injOn S.finite_toSet
  by_cases hs : s.Nonempty
  · have heq := (hs.ordConnected_iff_of_bdd hf.bddBelow hf.bddAbove).mp (h d t)
    exact ⟨sInf s, sSup s, fun n => (Set.ext_iff.mp heq n).trans mem_Icc.symm⟩
  · refine ⟨1, 0, fun n => ?_⟩
    change n ∈ s ↔ _
    rw [Set.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- The restriction of an integer linear form to any one of the three lines
is affine; either sign of the slope has order-connected interval preimages. -/
private theorem strip_connected (d : Weyl25.Dir) (t u v lo hi : ℤ) :
    Set.OrdConnected {n : ℤ | u * (d.pt t n).1 + v * (d.pt t n).2 ∈ Icc lo hi} := by
  have affine (a b : ℤ) : Set.OrdConnected {n : ℤ | a * n + b ∈ Icc lo hi} := by
    simp only [mem_Icc]
    change Set.OrdConnected ((fun n : ℤ => a * n + b) ⁻¹' Set.Icc lo hi)
    rcases le_total 0 a with ha | ha
    · exact Set.ordConnected_Icc.preimage_mono fun _ _ h =>
        add_le_add_left (mul_le_mul_of_nonneg_left h ha) b
    · exact Set.ordConnected_Icc.preimage_anti fun _ _ h =>
        add_le_add_left (mul_le_mul_of_nonpos_left h ha) b
  cases d with
  | horiz => exact affine u (v * t)
  | vert => simpa only [Weyl25.Dir.pt, add_comm (u * t)] using affine v (u * t)
  | diag => simpa only [Weyl25.Dir.pt, mul_add, ← add_assoc, ← add_mul] using affine (u + v) (v * t)

/-- No orientation, scale, or nonemptiness assumptions are needed for slicing. -/
theorem gateSlices (N : ℕ) (ori : Ang) : Weyl25.sliceIntervals (gate N ori) := by
  apply sliceIntervals_of_ordConnected
  intro d t
  have cut := strip_connected d t
  have hbox := (cut 1 0 (-N) N).inter (cut 0 1 (-N) N)
  have hpos := (cut ori.1 ori.2 1 N).inter ((cut ori.1 (-ori.2) 1 N).inter
    ((cut ori.2 ori.1 1 N).inter (cut (-ori.2) ori.1 1 N)))
  simpa only [← Set.ofPred_and, one_mul, zero_mul, zero_add, add_zero, neg_mul,
    mem_gate, box, pos, L₁, L₂, L₃, L₄, sub_eq_add_neg] using hbox.inter hpos

/-- The signed spin norm is in the product of the two bands; division-free
bounds work even before imposing positivity of the scale. -/
theorem spinNormBand {l : ℕ} (B : PrimeBand l) {i j : Ang}
    (hi : i ∈ B.reps) (hj : j ∈ B.reps) :
    (short l : ℤ) ^ 2 ≤ 16 * D (GramElim.signedSpin i j) ∧
      D (GramElim.signedSpin i j) ≤ (short l : ℤ) ^ 2 := by
  have hiD : 0 ≤ D i := by unfold D; positivity
  have hjD : 0 ≤ D j := by unfold D; positivity
  obtain ⟨hilo, hihi⟩ := B.band i hi
  obtain ⟨hjlo, hjhi⟩ := B.band j hj
  rw [GramElim.signedSpin_norm]
  constructor
  · calc
      (short l : ℤ) ^ 2 = (short l : ℤ) * (short l : ℤ) := pow_two _
      _ ≤ (4 * D i) * (4 * D j) := mul_le_mul hilo hjlo (Nat.cast_nonneg _) (by positivity)
      _ = 16 * (D i * D j) := by ring
  · simpa only [pow_two] using mul_le_mul hihi hjhi hjD (Nat.cast_nonneg _)

/-- Squared Euclidean norm of the two unreflected physical coordinates. -/
theorem physicalNormSq (ori w : Ang) :
    (L₁ ori w) ^ 2 + (L₄ ori w) ^ 2 = D ori * (w.1 ^ 2 + w.2 ^ 2) := by
  unfold L₁ L₄ D
  ring

/-- The norm bound alone confines the gate to a disk; only slots one and four
are needed once the point is known to belong to the gate. -/
theorem gateRadiusSq_of_norm {M N R : ℕ} {ori w : Ang} (hM : 0 < M) (hN : N = M * R)
    (hD : (M : ℤ) ^ 2 ≤ 16 * D ori) (hw : w ∈ gate N ori) :
    w.1 ^ 2 + w.2 ^ 2 ≤ 32 * (R : ℤ) ^ 2 := by
  have slot {z : ℤ} (hz : z ∈ pos N) : z ^ 2 ≤ (N : ℤ) ^ 2 := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hz
    exact pow_le_pow_left₀ (by omega) hu 2
  obtain ⟨_, h₁, _, _, h₄⟩ := mem_gate.mp hw
  have hn : D ori * (w.1 ^ 2 + w.2 ^ 2) ≤ 2 * (N : ℤ) ^ 2 := by
    rw [← physicalNormSq, two_mul]
    exact add_le_add (slot h₁) (slot h₄)
  refine le_of_mul_le_mul_left (a := (M : ℤ) ^ 2) ?_ (sq_pos_of_pos (Nat.cast_pos.mpr hM))
  calc
    (M : ℤ) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) ≤ (16 * D ori) * (w.1 ^ 2 + w.2 ^ 2) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = 16 * (D ori * (w.1 ^ 2 + w.2 ^ 2)) := mul_assoc ..
    _ ≤ 16 * (2 * (N : ℤ) ^ 2) := mul_le_mul_of_nonneg_left hn (by decide)
    _ = (M : ℤ) ^ 2 * (32 * (R : ℤ) ^ 2) := by rw [hN, Nat.cast_mul]; ring

/-- Coordinate form of the disk estimate, at the natural-number Weyl radius. -/
theorem gateBound_of_norm {M N R : ℕ} {ori : Ang} (hM : 0 < M) (hN : N = M * R)
    (hD : (M : ℤ) ^ 2 ≤ 16 * D ori) :
    ∀ w ∈ gate N ori, |w.1| ≤ ((8 * R : ℕ) : ℤ) ∧ |w.2| ≤ ((8 * R : ℕ) : ℤ) := by
  intro w hw
  have hsum := gateRadiusSq_of_norm hM hN hD hw
  have hX : 32 * (R : ℤ) ^ 2 ≤ ((8 * R : ℕ) : ℤ) ^ 2 := by
    push_cast
    nlinarith only [sq_nonneg (R : ℤ)]
  have hs := hsum.trans hX
  exact ⟨abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg w.2)).trans hs) (Nat.cast_nonneg _),
    abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg w.1)).trans hs) (Nat.cast_nonneg _)⟩

/-- The `hbox` input to the Weyl estimate, on a signed spin from the band. -/
theorem gateBound {l N R : ℕ} (B : PrimeBand l) {i j : Ang}
    (hi : i ∈ B.reps) (hj : j ∈ B.reps) (hM : 0 < short l) (hN : N = short l * R) :
    ∀ w ∈ gate N (GramElim.signedSpin i j),
      |w.1| ≤ ((8 * R : ℕ) : ℤ) ∧ |w.2| ≤ ((8 * R : ℕ) : ℤ) :=
  gateBound_of_norm hM hN (spinNormBand B hi hj).1

/-- Counting integer points in the enclosing square does not cost a factor of `N`. -/
theorem gateCard_of_bound {N X : ℕ} {ori : Ang}
    (hb : ∀ w ∈ gate N ori, |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) :
    (gate N ori).card ≤ (2 * X + 1) ^ 2 := by
  have hsub : gate N ori ⊆ (box X) ×ˢ (box X) := by
    intro w hw
    obtain ⟨hx, hy⟩ := hb w hw
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hx), mem_Icc.mpr (abs_le.mp hy)⟩
  have hc : (box X).card = 2 * X + 1 := by rw [box, Int.card_Icc]; omega
  simpa only [card_product, hc, pow_two] using card_le_card hsub

theorem gateCard {l N R : ℕ} (B : PrimeBand l) {i j : Ang}
    (hi : i ∈ B.reps) (hj : j ∈ B.reps) (hM : 0 < short l) (hN : N = short l * R) :
    (gate N (GramElim.signedSpin i j)).card ≤ (2 * (8 * R) + 1) ^ 2 :=
  gateCard_of_bound (gateBound B hi hj hM hN)

/-- At the ensemble parameters, the quotient `bigN l / short l` is exact. -/
theorem bigN_eq_short_mul_div (l : ℕ) : bigN l = short l * (bigN l / short l) := by
  have h : bigN l = short l * l ^ 99998 := by
    unfold bigN short
    rw [← pow_add]
  exact (Nat.mul_div_cancel' (show short l ∣ bigN l from ⟨_, h⟩)).symm

/-- Ready-to-use specialization to the ensemble with no factorization premise. -/
theorem gateBound_bigN {l : ℕ} (B : PrimeBand l) {i j : Ang}
    (hi : i ∈ B.reps) (hj : j ∈ B.reps) (hM : 0 < short l) :
    ∀ w ∈ gate (bigN l) (GramElim.signedSpin i j),
      |w.1| ≤ ((8 * (bigN l / short l) : ℕ) : ℤ) ∧ |w.2| ≤ ((8 * (bigN l / short l) : ℕ) : ℤ) :=
  gateBound B hi hj hM (bigN_eq_short_mul_div l)

theorem gateCard_bigN {l : ℕ} (B : PrimeBand l) {i j : Ang}
    (hi : i ∈ B.reps) (hj : j ∈ B.reps) (hM : 0 < short l) :
    (gate (bigN l) (GramElim.signedSpin i j)).card ≤ (2 * (8 * (bigN l / short l)) + 1) ^ 2 :=
  gateCard B hi hj hM (bigN_eq_short_mul_div l)

end E773.GramPhys22
