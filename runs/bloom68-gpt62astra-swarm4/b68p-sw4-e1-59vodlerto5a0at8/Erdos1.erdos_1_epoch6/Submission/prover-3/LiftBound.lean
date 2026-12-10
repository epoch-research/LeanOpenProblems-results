import Submission.LiftPoly
import Submission.LiftKern
import Submission.LiftScale
import Submission.TriangularGroup
import Submission.BitPack

/-!
# Lifting a small finite-group example to the integers

A balanced kernel lattice with no nonzero ternary vector has minimum at least two in
the maximum norm. Its triangular basis persists as the large part of a saturated
perturbation. The associated normal gives a proper integer box of arbitrarily large
binary side length while the normal size is controlled by the triangular determinant.
-/

namespace DSSCounter
open scoped Matrix
open Filter

private def adjSize {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) : ℤ :=
  ∑ i, ∑ j, |C.adjugate i j|

private lemma adjSize_nonneg {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) : 0 ≤ adjSize C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma coord_bound {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) (hd : 0 < C.det)
    (x : Fin d → ℤ) (M : ℤ) (hM : 0 ≤ M) (hcx : ∀ i, |(C *ᵥ x) i| ≤ M) (i : Fin d) :
    |x i| ≤ adjSize C * M := by
  have he : C.adjugate *ᵥ (C *ᵥ x) = C.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have he' : C.det * x i = ∑ j, C.adjugate i j * (C *ᵥ x) j := (congrFun he i).symm
  calc
    |x i| ≤ C.det * |x i| := by nlinarith [abs_nonneg (x i), show 1 ≤ C.det by omega]
    _ = |∑ j, C.adjugate i j * (C *ᵥ x) j| := by rw [← he', abs_mul, abs_of_pos hd]
    _ ≤ ∑ j, |C.adjugate i j * (C *ᵥ x) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |C.adjugate i j| * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcx j) (abs_nonneg _)
    _ = (∑ j, |C.adjugate i j|) * M := by rw [Finset.sum_mul]
    _ ≤ adjSize C * M := by
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun p (_ : p ∈ Finset.univ) =>
          Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C.adjugate p j)))
          (Finset.mem_univ i)) hM

private def balance {d : ℕ} (v : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  Fin.snoc (α := fun _ => ℤ) v (-(∑ i, v i))

private theorem sum_balance {d : ℕ} (v : Fin d → ℤ) : ∑ i, balance v i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [balance]

private theorem balance_relation {G : Type*} [AddCommGroup G] {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℤ) (b : Fin (d+1) → G)
    (hcol : ∀ j, ∑ i, C i j • (b i.castSucc - b (Fin.last d)) = 0)
    (x : Fin d → ℤ) : ∑ i, balance (C *ᵥ x) i • b i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [balance, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, ← sub_eq_add_neg,
    Finset.sum_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hx := congrArg (fun g : G => x j • g) (hcol j)
  simpa only [Finset.smul_sum, smul_smul, smul_zero, mul_comm] using hx

private def errPart {d : ℕ} (x : Fin d → ℤ) (i : Fin (d+1)) : ℤ :=
  let u := Fin.snoc (α := fun _ => ℤ) x 0
  Fin.snoc (α := fun _ => ℤ) (fun j => u j.succ) (u 0 - ∑ j : Fin d, u j.succ) i

private lemma coords_expand {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) (t : ℤ)
    (z : Fin (d+1) → ℤ) (x : Fin d → ℤ)
    (hz : rotateSum z = uLift C t *ᵥ Fin.snoc (α := fun _ => ℤ) x 0) (i : Fin (d+1)) :
    z i = t * balance (C *ᵥ x) i + errPart x i := by
  obtain ⟨hcast, hsum⟩ := rotateSum_eq_uLift_mulVec_components C t z x hz
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_castSucc] at hsum
    simp only [hcast, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    simp only [balance, errPart, Fin.snoc_last, mul_neg]
    linarith
  · simpa only [balance, errPart, Fin.snoc_castSucc] using hcast j

private lemma errPart_bound {d : ℕ} (x : Fin d → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hx : ∀ i, |x i| ≤ B) (i : Fin (d+1)) : |errPart x i| ≤ (d+1 : ℤ) * B := by
  let u := Fin.snoc (α := fun _ => ℤ) x 0
  have hu : ∀ j, |u j| ≤ B := fun j => Fin.lastCases (by simpa [u] using hB)
    (fun j => by simpa [u] using hx j) j
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [errPart, Fin.snoc_last]
    change |u 0 - ∑ j : Fin d, u j.succ| ≤ _
    calc
      |u 0 - ∑ j : Fin d, u j.succ| ≤ |u 0| + |∑ j : Fin d, u j.succ| := abs_sub _ _
      _ ≤ B + ∑ j : Fin d, |u j.succ| := add_le_add (hu _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ B + ∑ _j : Fin d, B := add_le_add (le_refl B) (Finset.sum_le_sum fun (j : Fin d) _ => hu j.succ)
      _ = _ := by simp; ring
  · simp only [errPart, Fin.snoc_castSucc]
    exact (hu j.succ).trans (by nlinarith [Int.natCast_nonneg d])

/-- One fixed offset absorbs the perturbation in every scale. -/
private lemma exists_offset {G : Type*} [AddCommGroup G] {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℤ) (htri : ∀ i j, i < j → C i j = 0) (hd : 0 < C.det)
    (b : Fin (d+1) → G)
    (hcol : ∀ j, ∑ i, C i j • (b i.castSucc - b (Fin.last d)) = 0)
    (hweak : ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → ∑ i, z i = 0 →
        (∑ i, z i • b i) = 0 → z = 0) :
    ∃ L : ℕ, ∀ m : ℕ, ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| < (2 : ℤ)^(m+1)) →
      (∑ i, z i * liftWeight C ((2:ℤ)^m+L) i) = 0 → z = 0 := by
  classical
  let L := ((d+1:ℤ) * adjSize C).toNat
  have hL : (L : ℤ) = (d+1:ℤ) * adjSize C := Int.toNat_of_nonneg <|
    mul_nonneg (by positivity) (adjSize_nonneg C)
  refine ⟨L, ?_⟩
  intro m z hsmall hrel
  let t : ℤ := (2:ℤ)^m+L
  obtain ⟨x, hx⟩ := exists_rotateSum_eq_uLift_mulVec C t z (uLift_mul_invLift C htri t) hrel
  let v := balance (C *ᵥ x)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  let M := |v j|
  have hm : ∀ i, |v i| ≤ M := fun i => hj _ (Finset.mem_univ i)
  have hM : 0 ≤ M := abs_nonneg _
  have hh : ∀ i, |(C *ᵥ x) i| ≤ M := fun i => by simpa [v, balance] using hm i.castSucc
  have hb (i) : |x i| ≤ adjSize C * M := coord_bound C hd x M hM hh i
  have herr (i) : |errPart x i| ≤ L * M := by
    rw [hL, mul_assoc]
    exact errPart_bound x _ (mul_nonneg (adjSize_nonneg _) hM) hb i
  have hlin (i) : z i = t * v i + errPart x i := coords_expand C t z x hx i
  have : t * M ≤ |z j| + L * M := by
    calc
      t * M = |z j - errPart x j| := by rw [hlin, add_sub_cancel_right, abs_mul, abs_of_nonneg (show 0 ≤ t by positivity)]
      _ ≤ |z j| + |errPart x j| := abs_sub _ _
      _ ≤ _ := add_le_add (le_refl _) (herr j)
  have hmul : (2:ℤ)^m * M < 2^m * 2 := by
    have hj' := hsmall j
    rw [pow_succ] at hj'
    dsimp only [t] at this
    nlinarith
  have hzv : v = 0 := hweak v (fun i => (hm i).trans (by have := lt_of_mul_lt_mul_left hmul (by positivity : (0:ℤ) ≤ 2^m); omega))
    (sum_balance _) (balance_relation C b hcol x)
  have hzero : M = 0 := by simp [M, hzv]
  funext i
  have h0 : v i = 0 := congrFun hzv i
  have e0 := herr i
  rw [hzero, mul_zero, abs_nonpos_iff] at e0
  simp [hlin, h0, e0]

/-- A balanced sum-distinct family in a finite group yields a proper integer box of
binary side length whose packing ratio is at least the finite-group ratio up to a
fixed factor. -/
theorem exists_lift_weak_group (G : Type) [Fintype G] [AddCommGroup G] (d : ℕ)
    (b : Fin (d+1) → G)
    (hweak : ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
        (∑ i, z i • b i) = 0 → z = 0) :
    ∃ (k : ℕ) (w : Fin (d+1) → ℤ) (W : ℤ), 0 < k ∧
      (∀ z : Fin (d+1) → ℤ, (∀ i, |z i| < (2:ℤ)^k) → (∑ i, z i * w i) = 0 → z = 0) ∧
      (∀ i, |w i| ≤ W) ∧ (W : ℝ) * 2^d ≤ 4 * Fintype.card G * 2^(d*k) := by
  classical
  obtain ⟨C, htri, hdiag, hprod, hcol⟩ := exists_triangular_relations G d b
  let C' : Matrix (Fin d) (Fin d) ℤ := C
  have hdet : 0 < C'.det := by
    rw [Matrix.det_of_isLowerTriangular C' (fun {i j} hij => htri i j hij)]
    exact Finset.prod_pos fun i _ => hdiag i
  obtain ⟨L, hL⟩ := exists_offset C' htri hdet b hcol hweak
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (eventually_abs_liftWeight_le C' htri hdiag)
  obtain ⟨m, hm, hscale⟩ := exists_liftScale d L B
  let t : ℕ := 2^m + L
  let I : ℤ := ∏ i, C' i i
  have hI : 0 < I := Finset.prod_pos fun i _ => hdiag i
  refine ⟨m+1, liftWeight C' (t:ℤ), 2*I*(t:ℤ)^d, Nat.succ_pos _, ?_, hB _ hm, ?_⟩
  · simpa [t] using hL m
  · have hprod' : (I : ℝ) ≤ Fintype.card G := by exact_mod_cast hprod
    push_cast
    calc
      2*(I:ℝ)*(t:ℝ)^d*2^d ≤ 2*I*(2*((2:ℝ)^m)^d)*2^d := by gcongr
      _ ≤ 4*(Fintype.card G:ℝ)*(((2:ℝ)^m)^d*2^d) := by
        calc
          _ = 4*(I:ℝ)*(((2:ℝ)^m)^d*2^d) := by ring
          _ ≤ _ := by gcongr
      _ = 4*Fintype.card G*2^(d*(m+1)) := by
        rw [← pow_mul, ← pow_add, Nat.mul_comm m d, Nat.mul_add, Nat.mul_one]

/-- The finite-group criterion for the disproof. -/
theorem disproof_of_small_weak_groups
    (h : ∀ ε > (0:ℝ), ∃ (d:ℕ) (G:Type) (_ : Fintype G) (_ : AddCommGroup G)
      (b : Fin (d+1) → G), (Fintype.card G : ℝ) < ε * 2^(d+1) ∧
      ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
        (∑ i, z i • b i) = 0 → z = 0) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ)
      (_ : A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective),
      N ≠ 0 → C * 2 ^ A.card < N) := by
  apply disproof_of_bitPack_bounds
  intro ε hε
  obtain ⟨d, G, fG, aG, b, hsmall, hweak⟩ := h (ε/8) (by positivity)
  obtain ⟨k, w, W, hk, hker, hW, hbound⟩ := exists_lift_weak_group G d b hweak
  refine ⟨d, k, w, W, hk, hker, hW, ?_⟩
  apply le_of_mul_le_mul_right (a := (2:ℝ)^d) _ (by positivity)
  calc
    (W:ℝ) * 2^d ≤ 4*Fintype.card G*2^(d*k) := hbound
    _ ≤ (ε*2^d)*2^(d*k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [pow_succ] at hsmall
      linarith
    _ = (ε*2^(d*k))*2^d := by ring

end DSSCounter
