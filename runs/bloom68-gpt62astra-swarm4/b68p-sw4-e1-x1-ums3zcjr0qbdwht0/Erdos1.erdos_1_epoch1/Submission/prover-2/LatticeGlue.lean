import FormalConjecturesUtil

/-! # Cube-lattice substitution using one-port blocks -/
namespace Erdos1.LatticeGlue
open Matrix
open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}

def separate (p : ℕ) (I : Type*) : (Fin (p+1) × I) ≃ I ⊕ (Fin p × I) where
  toFun := fun ⟨j,i⟩ => Fin.cases (.inl i) (fun j' => .inr (j',i)) j
  invFun := Sum.elim (fun i => (0,i)) (fun ⟨j,i⟩ => (j.succ,i))
  left_inv := by rintro ⟨j,i⟩; refine Fin.cases ?_ (fun j' => ?_) j <;> rfl
  right_inv := by rintro (i | ⟨j,i⟩) <;> rfl
@[simp] lemma separate_zero (i : I) : separate p I (0,i) = .inl i := rfl
@[simp] lemma separate_succ (j : Fin p) (i : I) : separate p I (j.succ,i) = .inr (j,i) := rfl

def pre (p : ℕ) (A : Matrix I I ℚ) : Matrix (Fin (p+1) × I) (Fin (p+1) × I) ℚ :=
  (fromBlocks A (Matrix.of fun i (v : Fin p × I) => if v.2 = i then (-1:ℚ) else 0) 0 1).submatrix
    (separate p I) (separate p I)
@[simp] lemma pre_det (A : Matrix I I ℚ) : (pre p A).det = A.det := by
  simp [pre, det_fromBlocks_zero₂₁]
@[simp] lemma pre_00 (A : Matrix I I ℚ) (i j : I) : pre p A (0,i) (0,j) = A i j := rfl
@[simp] lemma pre_0s (A : Matrix I I ℚ) (i j : I) (k : Fin p) :
    pre p A (0,i) (k.succ,j) = if j = i then -1 else 0 := rfl
@[simp] lemma pre_s0 (A : Matrix I I ℚ) (i j : I) (k : Fin p) :
    pre p A (k.succ,i) (0,j) = 0 := rfl
@[simp] lemma pre_ss (A : Matrix I I ℚ) (i j : I) (k l : Fin p) :
    pre p A (k.succ,i) (l.succ,j) = if (k,i) = (l,j) then 1 else 0 := rfl
lemma pre_head (A : Matrix I I ℚ) (z : Fin (p+1) × I → ℚ) (i : I) :
    (pre p A *ᵥ z) (0,i) = (A *ᵥ fun t => z (0,t)) i - ∑ k : Fin p, z (k.succ,i) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, ite_mul, sub_eq_add_neg]
lemma pre_tail (A : Matrix I I ℚ) (z : Fin (p+1) × I → ℚ) (i : I) (j : Fin p) :
    (pre p A *ᵥ z) (j.succ,i) = z (j.succ,i) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, ite_mul,
    Prod.ext_iff, ite_and]
lemma pre_sum_col (A : Matrix I I ℚ) (j : Fin (p+1)) (i : I) :
    (∑ v, pre p A v (j,i)) = Fin.cases (∑ t, A t i) (fun _ => 0) j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_succ, Prod.ext_iff, ite_and]

def lift (C : Matrix (Fin (p+1)) (Fin (p+1)) ℚ) (A : Matrix I I ℚ) :
    Matrix (Fin (p+1) × I) (Fin (p+1) × I) ℚ := blockDiagonal (fun _ : I => C) * pre p A
lemma lift_det (C : Matrix (Fin (p+1)) (Fin (p+1)) ℚ) (A : Matrix I I ℚ) :
    (lift C A).det = C.det ^ Fintype.card I * A.det := by
  simp [lift, det_mul, det_blockDiagonal]
lemma lift_apply (C : Matrix (Fin (p+1)) (Fin (p+1)) ℚ) (A : Matrix I I ℚ)
    (z : Fin (p+1) × I → ℚ) (j : Fin (p+1)) (i : I) :
    (lift C A *ᵥ z) (j,i) = (C *ᵥ fun l => (pre p A *ᵥ z) (l,i)) j := by
  rw [lift, ← mulVec_mulVec]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]
lemma lift_col (C : Matrix (Fin (p+1)) (Fin (p+1)) ℚ) (A : Matrix I I ℚ)
    {t : ℚ} (ht : ∀ j, ∑ i, C i j = t) (j : Fin (p+1)) (i : I) :
    ∑ v, lift C A v (j,i) = t * (Fin.cases (∑ k, A k i) (fun _ => 0) j) := by
  rw [← pre_sum_col A, Finset.mul_sum]
  simp only [lift, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨l,k⟩ _
  rw [← Finset.sum_mul, Fintype.sum_prod_type]
  simp [blockDiagonal_apply, ht]

def CubeFree {J : Type*} [Fintype J] (A : Matrix J J ℚ) : Prop :=
  ∀ z : J → ℤ, (∀ i, |(A *ᵥ (fun j => (z j : ℚ))) i| < 1) → ∀ i, z i = 0
def OnePort (C : Matrix (Fin (p+1)) (Fin (p+1)) ℚ) : Prop :=
  ∀ (x : ℚ) (z : Fin p → ℤ), (∀ j, |(C *ᵥ Fin.cases x (fun l => (z l : ℚ))) j| < 1) →
    |x + ∑ l, (z l : ℚ)| < 1
lemma lift_free (C : Matrix (Fin (p+1)) (Fin (p+1)) ℚ) (A : Matrix I I ℚ)
    (hP : OnePort C) (hC : CubeFree C) (hA : CubeFree A) : CubeFree (lift C A) := by
  intro z hz
  let x : I → ℚ := A *ᵥ (fun i => (z (0,i) : ℚ))
  let u (i : I) (l : Fin p) : ℤ := z (l.succ,i)
  have hp (i : I) (j : Fin (p+1)) :
      (pre p A *ᵥ (fun v => (z v : ℚ))) (j,i) =
        Fin.cases (x i - ∑ l, (u i l : ℚ)) (fun l => (u i l : ℚ)) j := by
    refine Fin.cases ?_ (fun l => ?_) j
    · exact pre_head A _ i
    · exact pre_tail A _ i l
  have hstar (i : I) (j : Fin (p+1)) :
      |(C *ᵥ Fin.cases (x i - ∑ l, (u i l : ℚ)) (fun l => (u i l : ℚ))) j| < 1 := by
    simpa only [lift_apply, hp] using hz (j,i)
  have hx (i : I) : |x i| < 1 := by
    simpa only [sub_add_cancel] using hP _ (u i) (hstar i)
  have hz0 : ∀ i, z (0,i) = 0 := hA _ hx
  have hx0 : x = 0 := by ext i; simp [x, hz0, mulVec, dotProduct]
  let zb (i : I) : Fin (p+1) → ℤ := Fin.cases (-(∑ a, u i a)) (u i)
  have hb (i : I) : (fun l => ((zb i l : ℤ) : ℚ)) =
      Fin.cases (x i - ∑ l, (u i l : ℚ)) (fun l => (u i l : ℚ)) := by
    funext b
    refine Fin.cases ?_ (fun l => ?_) b <;> simp [zb, hx0]
  have hzero (i : I) : ∀ l, zb i l = 0 := by
    apply hC
    intro j
    rw [hb i]
    exact hstar i j
  rintro ⟨j,i⟩
  refine Fin.cases ?_ (fun l => ?_) j
  · exact hz0 i
  · exact hzero i l.succ
end Erdos1.LatticeGlue
