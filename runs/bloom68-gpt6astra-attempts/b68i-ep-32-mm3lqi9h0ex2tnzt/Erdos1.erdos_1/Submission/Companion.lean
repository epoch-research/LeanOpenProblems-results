import Submission.Core

/-!
A balanced congruence lattice with a cyclic companion basis.
The lift used below is divisible by `r * (r - 1) + 1`; modulo that number,
the companion is a weighted cyclic shift. No resultant or genericity argument
is used.
-/

open Matrix
open scoped BigOperators

namespace Erdos1Counterexample

section CompanionMatrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The rows are `e_(i+1) - α_i e_0`, followed by `r e_0`. -/
def balancedCompanionMatrix (r : R) (α : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i => Fin.lastCases (Fin.cons r (fun _ => 0))
    (fun k => Fin.cons (-α k) (fun j => if k = j then 1 else 0)) i

@[simp] theorem balancedCompanionMatrix_castSucc_zero (r : R) (α : Fin n → R)
    (i : Fin n) : balancedCompanionMatrix r α i.castSucc 0 = -α i := by
  simp [balancedCompanionMatrix]

@[simp] theorem balancedCompanionMatrix_castSucc_succ (r : R) (α : Fin n → R)
    (i j : Fin n) :
    balancedCompanionMatrix r α i.castSucc j.succ = if i = j then 1 else 0 := by
  simp [balancedCompanionMatrix]

@[simp] theorem balancedCompanionMatrix_last_zero (r : R) (α : Fin n → R) :
    balancedCompanionMatrix r α (Fin.last n) 0 = r := by
  simp [balancedCompanionMatrix]

@[simp] theorem balancedCompanionMatrix_last_succ (r : R) (α : Fin n → R)
    (j : Fin n) : balancedCompanionMatrix r α (Fin.last n) j.succ = 0 := by
  simp [balancedCompanionMatrix]

@[simp] theorem balancedCompanionMatrix_mulVec_castSucc (r : R) (α : Fin n → R)
    (v : Fin (n + 1) → R) (i : Fin n) :
    (balancedCompanionMatrix r α *ᵥ v) i.castSucc = v i.succ - α i * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg, add_comm]

@[simp] theorem balancedCompanionMatrix_mulVec_last (r : R) (α : Fin n → R)
    (v : Fin (n + 1) → R) :
    (balancedCompanionMatrix r α *ᵥ v) (Fin.last n) = r * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Expansion along the last row leaves the identity minor. -/
theorem balancedCompanionMatrix_det (r : R) (α : Fin n → R) :
    (balancedCompanionMatrix r α).det = (-1) ^ n * r := by
  have hminor : (balancedCompanionMatrix r α).submatrix Fin.castSucc Fin.succ =
      (1 : Matrix (Fin n) (Fin n) R) := by
    ext i j
    simp [Matrix.submatrix, Matrix.one_apply]
  rw [Matrix.det_succ_row _ (Fin.last n)]
  simp [Fin.sum_univ_succ, hminor]

/-- The construction commutes with a change of coefficient ring. -/
@[simp] theorem balancedCompanionMatrix_map {S : Type*} [CommRing S]
    (f : R →+* S) (r : R) (α : Fin n → R) :
    (balancedCompanionMatrix r α).map f =
      balancedCompanionMatrix (f r) (fun i => f (α i)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.map_apply]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Matrix.map_apply]
    · by_cases hij : i = j <;> simp [Matrix.map_apply, hij]

/-- Before the first full circuit, a weighted shift sends `ones` to a vector
whose initial coordinates are `1` and whose final coordinates are `r`. -/
theorem balancedCompanionMatrix_zero_pow_ones (r : R) (k : ℕ) :
    k ≤ n + 1 → ∀ i : Fin (n + 1),
      ((balancedCompanionMatrix r (fun _ : Fin n => 0) ^ k) *ᵥ (fun _ => 1)) i =
        if i.val + k < n + 1 then 1 else r := by
  induction k with
  | zero =>
      intro _ i
      simp [i.isLt]
  | succ k ih =>
      intro hk i
      rw [pow_succ', ← mulVec_mulVec]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [balancedCompanionMatrix_mulVec_last, ih (by omega)]
        simp [show k < n + 1 by omega, show ¬n + (k + 1) < n + 1 by omega]
      · rw [balancedCompanionMatrix_mulVec_castSucc, ih (by omega)]
        simp only [zero_mul, sub_zero, Fin.val_succ, Fin.val_castSucc,
          Nat.add_comm, Nat.add_left_comm]

/-- The Krylov matrix of the weighted shift, written without matrix powers. -/
def companionShiftKrylov (r : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if i.val + j.val < n + 1 then 1 else r

/-- Successive columns differ in exactly one coordinate. -/
theorem companionShiftKrylov_col_sub (r : R) (j : Fin n) :
    (companionShiftKrylov r).col j.succ - (companionShiftKrylov r).col j.castSucc =
      (r - 1) • Pi.single j.rev.succ 1 := by
  ext i
  change (if i.val + (j.val + 1) < n + 1 then 1 else r) -
      (if i.val + j.val < n + 1 then 1 else r) =
    (r - 1) * ((Pi.single j.rev.succ 1 : Fin (n + 1) → R) i)
  by_cases hi : i = j.rev.succ
  · subst i
    have hlt : (j.rev.succ : Fin (n + 1)).val + j.val < n + 1 := by
      simp only [Fin.val_succ, Fin.val_rev]
      omega
    have hnlt : ¬(j.rev.succ : Fin (n + 1)).val + (j.val + 1) < n + 1 := by
      simp only [Fin.val_succ, Fin.val_rev]
      omega
    rw [if_neg hnlt, if_pos hlt, Pi.single_eq_same, mul_one]
  · have hne : i.val ≠ n - (j.val + 1) + 1 := by
      intro heq
      apply hi
      apply Fin.ext
      simpa using heq
    have hiff : i.val + (j.val + 1) < n + 1 ↔ i.val + j.val < n + 1 := by
      omega
    simp only [hiff, sub_self, Pi.single_eq_of_ne hi, mul_zero]

/-- The column differences give all nonzero-coordinate basis vectors; the
first column then gives the remaining one. Thus the determinant is a unit
whenever `r - 1` is a unit, over any commutative ring. -/
theorem companionShiftKrylov_isUnit_det (r : R) (hr : IsUnit (r - 1)) :
    IsUnit (companionShiftKrylov (n := n) r).det := by
  let W := companionShiftKrylov (n := n) r
  let L : Submodule R (Fin (n + 1) → R) := LinearMap.range W.mulVecLin
  have hcol (j : Fin (n + 1)) : W.col j ∈ L := by
    exact ⟨Pi.single j 1, Matrix.mulVec_single_one W j⟩
  have hsucc (i : Fin n) : (Pi.single i.succ 1 : Fin (n + 1) → R) ∈ L := by
    have hd := L.sub_mem (hcol i.rev.succ) (hcol i.rev.castSucc)
    change (companionShiftKrylov r).col i.rev.succ -
      (companionShiftKrylov r).col i.rev.castSucc ∈ L at hd
    rw [companionShiftKrylov_col_sub, Fin.rev_rev] at hd
    exact (L.smul_mem_iff_of_isUnit hr).mp hd
  have hones : (fun _ : Fin (n + 1) => (1 : R)) ∈ L := by
    have heq : W.col 0 = fun _ => 1 := by
      ext i
      change (if i.val + 0 < n + 1 then (1 : R) else r) = 1
      rw [Nat.add_zero, if_pos i.isLt]
    rw [← heq]
    exact hcol 0
  have hsum : (∑ i : Fin n, (Pi.single i.succ 1 : Fin (n + 1) → R)) ∈ L :=
    L.sum_mem fun i _ => hsucc i
  have hid : (fun _ : Fin (n + 1) => (1 : R)) =
      Pi.single 0 1 + ∑ i : Fin n, (Pi.single i.succ 1 : Fin (n + 1) → R) := by
    simpa only [Fin.sum_univ_succ] using
      (Finset.univ_sum_single (fun _ : Fin (n + 1) => (1 : R))).symm
  have hzero : (Pi.single 0 1 : Fin (n + 1) → R) ∈ L := by
    have hz := L.sub_mem hones hsum
    rwa [hid, add_sub_cancel_right] at hz
  have htop : L = ⊤ := by
    apply top_unique
    intro x _
    rw [pi_eq_sum_univ' x]
    apply L.sum_mem
    intro i _
    apply L.smul_mem
    exact Fin.cases hzero hsucc i
  apply (Matrix.isUnit_iff_isUnit_det W).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  exact LinearMap.range_eq_top.mp htop

end CompanionMatrix

/-- Row congruences and a nonsingular determinant turn balanced avoidance into
exactly the doubled-sum gap used in `Core`. -/
theorem gapTwo_of_balanced_rows {m r : ℕ} (a : Fin m → ℤ)
    (B : Matrix (Fin m) (Fin m) ℤ) (hbal : BalancedMod a r)
    (hdet : B.det ≠ 0) (hrow : ∀ i, (r : ℤ) ∣ (B *ᵥ a) i) : GapTwo B := by
  intro z hz hs
  have hx : B.transpose *ᵥ z = 0 := by
    apply hbal
    · intro i
      have hi := abs_lt.mp (hz i)
      omega
    · have hh := abs_lt.mp hs
      omega
    · change (r : ℤ) ∣ a ⬝ᵥ (B.transpose *ᵥ z)
      rw [dotProduct_mulVec, vecMul_transpose]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hrow i) (z i)
  exact Matrix.eq_zero_of_mulVec_eq_zero (by simpa using hdet) hx

/-- The Bezout lift is a multiple of the cyclicity modulus and preserves all
row congruences. Odd dimension gives the positive determinant `r`. -/
theorem exists_balancedCompanion_lifts {n r : ℕ} (a : Fin (n + 1) → ℤ)
    (hn : Odd (n + 1)) (hr : 1 < r) (hunit : IsCoprime (a 0) (r : ℤ))
    (hbal : BalancedMod a r) :
    ∃ α : Fin n → ℤ,
      (∀ i, ((r * (r - 1) + 1 : ℕ) : ℤ) ∣ α i) ∧
      (balancedCompanionMatrix (r : ℤ) α).det = (r : ℤ) ∧
      GapTwo (balancedCompanionMatrix (r : ℤ) α) := by
  obtain ⟨u, v, huv⟩ := hunit
  let α : Fin n → ℤ := fun i => ((r * (r - 1) + 1 : ℕ) : ℤ) * (u * a i.succ)
  have hcast : ((r * (r - 1) + 1 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have heven : Even n := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by omega⟩
  have hdet : (balancedCompanionMatrix (r : ℤ) α).det = (r : ℤ) := by
    rw [balancedCompanionMatrix_det, heven.neg_one_pow, one_mul]
  refine ⟨α, (fun i => ⟨u * a i.succ, rfl⟩), hdet, ?_⟩
  apply gapTwo_of_balanced_rows a _ hbal
  · rw [hdet]
    exact_mod_cast (by omega : r ≠ 0)
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [balancedCompanionMatrix_mulVec_last]
      exact dvd_mul_right _ _
    · simp only [balancedCompanionMatrix_mulVec_castSucc]
      refine ⟨a j.succ * (v - ((r : ℤ) - 1) * u * a 0), ?_⟩
      dsimp only [α]
      rw [hcast]
      linear_combination -a j.succ * huv

/-- Divisibility of the lifts by `h = r(r-1)+1` certifies cyclicity modulo
`h`. The inverse of `r-1` in this quotient is simply `-r`. -/
theorem balancedCompanionMatrix_krylov_ones_ne_zero {n r : ℕ}
    (hr : 1 < r) (α : Fin n → ℤ)
    (hα : ∀ i, ((r * (r - 1) + 1 : ℕ) : ℤ) ∣ α i) :
    (krylov (balancedCompanionMatrix (r : ℤ) α) (fun _ => 1)).det ≠ 0 := by
  let h : ℕ := r * (r - 1) + 1
  have hh : 1 < h := by
    have hp : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
    dsimp [h]
    omega
  let : Fact (1 < h) := ⟨hh⟩
  have hαzero (i : Fin n) : (α i : ZMod h) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (α i) h).mpr (hα i)
  have hrel : (r : ZMod h) * ((r : ZMod h) - 1) + 1 = 0 := by
    have heq := ZMod.natCast_self h
    change ((r * (r - 1) + 1 : ℕ) : ZMod h) = 0 at heq
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one] using heq
  have hrunit : IsUnit ((r : ZMod h) - 1) := by
    apply IsUnit.of_mul_eq_one (-(r : ZMod h))
    linear_combination -hrel
  have hmapB : (balancedCompanionMatrix (r : ℤ) α).map (Int.castRingHom (ZMod h)) =
      balancedCompanionMatrix (r : ZMod h) (fun _ => 0) := by
    rw [balancedCompanionMatrix_map]
    simp [hαzero]
  have hmapW :
      (krylov (balancedCompanionMatrix (r : ℤ) α) (fun _ => 1)).map
        (Int.castRingHom (ZMod h)) = companionShiftKrylov (r : ZMod h) := by
    ext i j
    change (Int.castRingHom (ZMod h))
        (((balancedCompanionMatrix (r : ℤ) α ^ j.val) *ᵥ (fun _ => 1)) i) =
      if i.val + j.val < n + 1 then 1 else (r : ZMod h)
    rw [RingHom.map_mulVec, Matrix.map_pow, hmapB]
    simp only [Function.comp_def, map_one]
    exact balancedCompanionMatrix_zero_pow_ones (r : ZMod h) j.val
      (Nat.le_of_lt j.isLt) i
  have hunit : IsUnit
      (((krylov (balancedCompanionMatrix (r : ℤ) α) (fun _ => 1)).det : ℤ) : ZMod h) := by
    change IsUnit ((Int.castRingHom (ZMod h)) _)
    rw [RingHom.map_det]
    change IsUnit ((krylov (balancedCompanionMatrix (r : ℤ) α) (fun _ => 1)).map
      (Int.castRingHom (ZMod h))).det
    rw [hmapW]
    exact companionShiftKrylov_isUnit_det (r : ZMod h) hrunit
  intro hz
  apply hunit.ne_zero
  simp [hz]

/-- Scaling the starting vector scales every Krylov column. -/
theorem krylov_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (v : Fin m → ℤ) (c : ℤ) : krylov B (c • v) = c • krylov B v := by
  ext i j
  exact congrFun (Matrix.mulVec_smul (B ^ j.val) c v) i

/-- The balanced-only companion/cyclicity bridge, with the exact doubled-vector
and doubled-sum conventions of `Core`. -/
theorem balanced_companion {n r : ℕ} (a : Fin (n + 1) → ℤ)
    (hn : Odd (n + 1)) (hr : 1 < r) (hunit : IsCoprime (a 0) (r : ℤ))
    (hbal : BalancedMod a r) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      B.det = (r : ℤ) ∧ (krylov B (fun _ => 2)).det ≠ 0 ∧ GapTwo B := by
  obtain ⟨α, hα, hdet, hgap⟩ := exists_balancedCompanion_lifts a hn hr hunit hbal
  let B := balancedCompanionMatrix (r : ℤ) α
  refine ⟨B, hdet, ?_, hgap⟩
  have hone : (krylov B (fun _ => 1)).det ≠ 0 :=
    balancedCompanionMatrix_krylov_ones_ne_zero hr α hα
  have htwo : (fun _ : Fin (n + 1) => (2 : ℤ)) =
      (2 : ℤ) • (fun _ : Fin (n + 1) => (1 : ℤ)) := by
    ext i
    simp
  rw [htwo, krylov_smul, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hone

end Erdos1Counterexample
