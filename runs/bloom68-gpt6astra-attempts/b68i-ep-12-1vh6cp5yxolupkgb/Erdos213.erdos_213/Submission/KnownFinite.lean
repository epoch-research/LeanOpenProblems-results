import Submission.ConfigCertificates

/-!
# Verified finite examples for Erdős 213

The coordinates below are the integral heptagon of Kurz--Noll--Rathbun--Simmons,
"Constructing 7-clusters" (arXiv:1312.2318). Every numerical assertion is checked
inside Lean. This proves the finite cases through seven, not the arbitrary-size conjecture.
-/

namespace Erdos213.KnownFinite

open EuclideanGeometry ConfigCertificates
open scoped Matrix

set_option maxHeartbeats 4000000 in
theorem circleDet_polynomial (a b c d : Plane) : circleDet a b c d =
    (b 0 - a 0) * ((c 1 - a 1) * ((d 0)^2 + (d 1)^2 - (a 0)^2 - (a 1)^2) -
      ((c 0)^2 + (c 1)^2 - (a 0)^2 - (a 1)^2) * (d 1 - a 1)) -
    (b 1 - a 1) * ((c 0 - a 0) * ((d 0)^2 + (d 1)^2 - (a 0)^2 - (a 1)^2) -
      ((c 0)^2 + (c 1)^2 - (a 0)^2 - (a 1)^2) * (d 0 - a 0)) +
    ((b 0)^2 + (b 1)^2 - (a 0)^2 - (a 1)^2) *
      ((c 0 - a 0) * (d 1 - a 1) - (c 1 - a 1) * (d 0 - a 0)) := by
  rw [circleDet_eq_matrix, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three]
  norm_num [Matrix.submatrix, Fin.succAbove, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_two, Matrix.cons_val_three,
    show (0 : Fin 4) < 2 from by decide,
    show (1 : Fin 4) < 2 from by decide,
    show (0 : Fin 4) < 3 from by decide,
    show (1 : Fin 4) < 3 from by decide,
    show (2 : Fin 4) < 3 from by decide,
    show (2 : Fin 3) ≠ 0 from by decide,
    show (2 : Fin 4) ≠ 0 from by decide,
    show (1 : Fin 3) ≤ 2 from by decide,
    show (1 : Fin 4) ≤ 2 from by decide,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  ring

noncomputable def ofInt (a : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun k => (a k : ℝ))

def iline (a b c : Fin 2 → ℤ) : ℤ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def icircle (a b c d : Fin 2 → ℤ) : ℤ :=
  (b 0 - a 0) * ((c 1 - a 1) * ((d 0)^2 + (d 1)^2 - (a 0)^2 - (a 1)^2) -
    ((c 0)^2 + (c 1)^2 - (a 0)^2 - (a 1)^2) * (d 1 - a 1)) -
  (b 1 - a 1) * ((c 0 - a 0) * ((d 0)^2 + (d 1)^2 - (a 0)^2 - (a 1)^2) -
    ((c 0)^2 + (c 1)^2 - (a 0)^2 - (a 1)^2) * (d 0 - a 0)) +
  ((b 0)^2 + (b 1)^2 - (a 0)^2 - (a 1)^2) *
    ((c 0 - a 0) * (d 1 - a 1) - (c 1 - a 1) * (d 0 - a 0))

theorem lineDet_ofInt (a b c : Fin 2 → ℤ) :
    lineDet (ofInt a) (ofInt b) (ofInt c) = (iline a b c : ℝ) := by
  rw [lineDet_eq]
  simp [ofInt, iline]

theorem circleDet_ofInt (a b c d : Fin 2 → ℤ) :
    circleDet (ofInt a) (ofInt b) (ofInt c) (ofInt d) = (icircle a b c d : ℝ) := by
  rw [circleDet_polynomial]
  simp [ofInt, icircle]

def coordinates : Fin 7 → Fin 2 → ℤ :=
  ![![0, 0],
    ![374400, -2230800],
    ![1081600, -1488240],
    ![-453024, -1630200],
    ![426725, -1630200],
    ![569088, -1291680],
    ![-439040, -1308720]]

def lengths : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400;
     2262000, 0, 1025440, 1022424, 602875, 959088, 1229600;
     1839760, 1025440, 0, 1541176, 670085, 548912, 1531200;
     1691976, 1022424, 1541176, 0, 879749, 1076712, 321784;
     1685125, 602875, 670085, 879749, 0, 367237, 923525;
     1411488, 959088, 548912, 1076712, 367237, 0, 1008272;
     1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]

noncomputable def points (i : Fin 7) : Plane := ofInt (coordinates i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem integer_line_certificate : ∀ i j k : Fin 7,
    i ≠ j → j ≠ k → i ≠ k → iline (coordinates i) (coordinates j) (coordinates k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem integer_circle_certificate : ∀ i j k l : Fin 7,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      icircle (coordinates i) (coordinates j) (coordinates k) (coordinates l) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem integer_distance_certificate : ∀ i j : Fin 7,
    (coordinates i 0 - coordinates j 0)^2 + (coordinates i 1 - coordinates j 1)^2 =
      (lengths i j)^2 := by
  decide +kernel

theorem line_certificate : Triplewise (fun i j k => lineDet (points i) (points j) (points k) ≠ 0) := by
  intro i j k hij hjk hik
  rw [points, points, points, lineDet_ofInt]
  exact_mod_cast integer_line_certificate i j k hij hjk hik

theorem circle_certificate : ∀ ⦃i j k l⦄,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (points i) (points j) (points k) (points l) ≠ 0 := by
  intro i j k l hij hik hil hjk hjl hkl
  rw [points, points, points, points, circleDet_ofInt]
  exact_mod_cast integer_circle_certificate i j k l hij hik hil hjk hjl hkl

theorem distance_certificate : ∀ ⦃i j⦄, i ≠ j → ∃ z : ℤ,
    (points i 0 - points j 0)^2 + (points i 1 - points j 1)^2 = (z : ℝ)^2 := by
  intro i j _
  refine ⟨lengths i j, ?_⟩
  change ((coordinates i 0 : ℝ) - (coordinates j 0 : ℝ))^2 +
    ((coordinates i 1 : ℝ) - (coordinates j 1 : ℝ))^2 = (lengths i j : ℝ)^2
  exact_mod_cast integer_distance_certificate i j

theorem points_injective : Function.Injective points :=
  injective_of_lineDet_ne_zero (by decide) line_certificate

theorem certified_seven : ∃ S : Set Plane, S.Finite ∧ S.ncard = 7 ∧ NonTrilinear S ∧
    (∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) :=
  configuration_of_certificates points (by decide) line_certificate circle_certificate distance_certificate

/-- Every cardinality through seven is obtained by taking a subset of the certified heptagon. -/
theorem certified_up_to_seven (n : ℕ) (hn : n ≤ 7) :
    ∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨S, hfinite, hcard, hline, hcircle, hdist⟩ := certified_seven
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (hcard ▸ hn)
  exact ⟨T, hfinite.subset hTS, hTcard, Set.Triplewise.mono hTS hline,
    fun Q hQ => hcircle Q ⟨hQ.1.trans hTS, hQ.2⟩, Set.Pairwise.mono hTS hdist⟩

end Erdos213.KnownFinite

