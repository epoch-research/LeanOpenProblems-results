import Submission.NormalForm

/-!
# Positive integral dilation and divisible distances

For `n ≥ 3`, `GoodConfigWithDivisibleDistances n M` is equivalent to the exact
`Erdos213Finite.GoodConfig n` whenever the integer `M` is positive. The extra
divisibility property belongs to the same set witness, with all the original
no-three-collinear and no-four-cospherical conditions retained.

Scaling an integer certificate keeps `q`, multiplies coordinate pairs and
lengths by `M`, and multiplies area and circle determinants by `M²` and `M⁴`.
Thus necessary prime-divisibility conditions alone are compatible with any
existing configuration; this does not establish existence for arbitrary `n`.
This module does not import or modify `Submission.Spec`.
-/

open EuclideanGeometry Erdos213Finite

namespace Erdos213NormalForm

/-- Positive integral scaling preserves every certificate condition. -/
def IntegerCertificate.dilate {n : ℕ} (C : IntegerCertificate n) (M : ℤ) (hM : 0 < M) :
    IntegerCertificate n where
  q := C.q
  q_pos := C.q_pos
  c i := scale M (C.c i)
  d i j := M * C.d i j
  injective := by
    intro i j hij
    apply C.injective
    exact Prod.ext (mul_left_cancel₀ (ne_of_gt hM) (congrArg Prod.fst hij))
      (mul_left_cancel₀ (ne_of_gt hM) (congrArg Prod.snd hij))
  nonneg i j := mul_nonneg hM.le (C.nonneg i j)
  sq_dist i j := by
    dsimp only [scale]
    calc
      _ = M ^ 2 * (((C.c i).1 - (C.c j).1) ^ 2 +
          C.q * ((C.c i).2 - (C.c j).2) ^ 2) := by ring
      _ = _ := by rw [C.sq_dist]; ring
  area_ne i j k hij hjk hik := by
    rw [area_scale]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hM)) (C.area_ne i j k hij hjk hik)
  circle_ne i j k l hij hik hil hjk hjl hkl := by
    rw [circleDet_scale]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hM)) (C.circle_ne i j k l hij hik hil hjk hjl hkl)

@[simp] theorem IntegerCertificate.dilate_q {n : ℕ} (C : IntegerCertificate n)
    (M : ℤ) (hM : 0 < M) : (C.dilate M hM).q = C.q := rfl

@[simp] theorem IntegerCertificate.dilate_c {n : ℕ} (C : IntegerCertificate n)
    (M : ℤ) (hM : 0 < M) (i : Fin n) :
    (C.dilate M hM).c i = scale M (C.c i) := rfl

@[simp] theorem IntegerCertificate.dilate_d {n : ℕ} (C : IntegerCertificate n)
    (M : ℤ) (hM : 0 < M) (i j : Fin n) :
    (C.dilate M hM).d i j = M * C.d i j := rfl

/-- Every entry of the scaled distance table is divisible by the scale. -/
theorem IntegerCertificate.dvd_dilate_d {n : ℕ} (C : IntegerCertificate n)
    (M : ℤ) (hM : 0 < M) (i j : Fin n) : M ∣ (C.dilate M hM).d i j :=
  ⟨C.d i j, rfl⟩

/-- The arithmetic scale-invariance check, including diagonal entries. -/
theorem exists_integerCertificate_dvd_of_goodConfig {n : ℕ} (hn : 3 ≤ n)
    (h : GoodConfig n) (M : ℤ) (hM : 0 < M) :
    ∃ D : IntegerCertificate n, ∀ i j, M ∣ D.d i j := by
  obtain ⟨C⟩ := (goodConfig_iff_integerCertificate hn).mp h
  exact ⟨C.dilate M hM, C.dvd_dilate_d M hM⟩

end Erdos213NormalForm

namespace Erdos213Dilation

/-- The exact original witness, with all its integer distances divisible by `M`.
The integrality and divisibility requirements refer to the same set. -/
def GoodConfigWithDivisibleDistances (n : ℕ) (M : ℤ) : Prop :=
  ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun x y => dist x y ∈ Set.range Int.cast) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ d : ℤ, (d : ℝ) = dist x y ∧ M ∣ d

/-- Forgetting divisibility retains the unchanged configuration predicate. -/
theorem GoodConfigWithDivisibleDistances.goodConfig {n : ℕ} {M : ℤ}
    (h : GoodConfigWithDivisibleDistances n M) : GoodConfig n := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist, _⟩ := h
  exact ⟨S, hfin, hcard, htri, hcircle, hdist⟩

end Erdos213Dilation

namespace Erdos213NormalForm

open Erdos213Dilation

/-- Explicitly realize the certificate, retaining divisibility on its range set.
This direction needs no lower bound on `n` and no positivity assumption on `M`. -/
theorem IntegerCertificate.goodConfigWithDivisibleDistances {n : ℕ}
    (C : IntegerCertificate n) {M : ℤ} (hdiv : ∀ i j, M ∣ C.d i j) :
    GoodConfigWithDivisibleDistances n M := by
  let s : ℝ := Real.sqrt (C.q : ℝ)
  let p : Fin n → ℝ² := fun i => point s (C.c i)
  have hs : s ^ 2 = (C.q : ℝ) := Real.sq_sqrt (by exact_mod_cast C.q_pos.le)
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast C.q_pos))
  have hinj : Function.Injective p := by
    intro i j h
    apply C.injective
    apply Prod.ext
    · have h0 := congrArg (fun P : ℝ² => P 0) h
      simp only [p, point_zero] at h0
      exact_mod_cast h0
    · have h1 := congrArg (fun P : ℝ² => P 1) h
      simp only [p, point_one] at h1
      exact_mod_cast (mul_right_cancel₀ hs0 h1)
  have hd (i j : Fin n) : (C.d i j : ℝ) = dist (p i) (p j) :=
    (dist_eq_of_sq s C.q hs _ _ _ (C.nonneg i j) (C.sq_dist i j)).symm
  refine ⟨Set.range p, Set.finite_range p, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using Set.ncard_range_of_injective hinj
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ hij hjk hik
    exact not_collinear_of_area s hs0 _ _ _ (C.area_ne i j k
      (fun h => hij (congrArg p h)) (fun h => hjk (congrArg p h))
      (fun h => hik (congrArg p h)))
  · rintro Q ⟨hQS, hcard⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ :=
      Set.ncard_eq_four.mp hcard
    obtain ⟨i, rfl⟩ := hQS (show a ∈ ({a, b, c, d} : Set ℝ²) by simp)
    obtain ⟨j, rfl⟩ := hQS (show b ∈ ({p i, b, c, d} : Set ℝ²) by simp)
    obtain ⟨k, rfl⟩ := hQS (show c ∈ ({p i, p j, c, d} : Set ℝ²) by simp)
    obtain ⟨l, rfl⟩ := hQS (show d ∈ ({p i, p j, p k, d} : Set ℝ²) by simp)
    exact not_cospherical_of_circleDet s C.q hs _ _ _ _ (C.circle_ne i j k l
      (fun h => hab (congrArg p h)) (fun h => hac (congrArg p h))
      (fun h => had (congrArg p h)) (fun h => hbc (congrArg p h))
      (fun h => hbd (congrArg p h)) (fun h => hcd (congrArg p h)))
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ _
    exact ⟨C.d i j, hd i j⟩
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ _
    exact ⟨C.d i j, hd i j, hdiv i j⟩

end Erdos213NormalForm

namespace Erdos213Dilation

open Erdos213NormalForm

/-- **Scale invariance:** requiring every distance to be a multiple of any fixed
positive integer does not change the existence problem for `n ≥ 3`. -/
theorem goodConfig_iff_divisibleDistances {n : ℕ} (hn : 3 ≤ n)
    (M : ℤ) (hM : 0 < M) :
    GoodConfig n ↔ GoodConfigWithDivisibleDistances n M := by
  constructor
  · intro h
    obtain ⟨D, hD⟩ := exists_integerCertificate_dvd_of_goodConfig hn h M hM
    exact D.goodConfigWithDivisibleDistances hD
  · exact GoodConfigWithDivisibleDistances.goodConfig

/-- The same equivalence, oriented as a forgetful characterization. -/
theorem goodConfigWithDivisibleDistances_iff {n : ℕ} (hn : 3 ≤ n)
    (M : ℤ) (hM : 0 < M) :
    GoodConfigWithDivisibleDistances n M ↔ GoodConfig n :=
  (goodConfig_iff_divisibleDistances hn M hM).symm

end Erdos213Dilation
