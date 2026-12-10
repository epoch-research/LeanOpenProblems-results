import Submission.E101.Weld.TileAtlas

/-! # Finite-place and archimedean flags for a second catalogue

Use the sum of coordinate absolute values (also at finite places). It is
positive on every used ray and homogeneous, so no covector avoiding an
adaptive crop has to be selected. If all columns of a basis in one literal
template have small image under `M`, multiplying by the fixed inverse basis
matrix bounds `M` itself. The exceptional lists are over characteristic zero;
there is **no enlargement of the first exceptional prime set** here. -/
namespace E101.Weld.Arithmetic
open Finset Matrix Local Function Real
open scoped Classical
noncomputable section
variable {K I τ T : Type*} [Field K] {m b : ℕ}

/-- Homogeneous size in rational coordinates for an arbitrary absolute value. -/
def size (v : AbsoluteValue K ℝ) (x : Vec m K) : ℝ := ∑ j, v (x j)
def mass (v : AbsoluteValue K ℝ) (M : Mat m K) : ℝ := ∑ j, size v (M.col j)

theorem size_nonneg (v : AbsoluteValue K ℝ) (x : Vec m K) : 0 ≤ size v x := sum_nonneg fun _ _ => v.nonneg _

theorem size_pos (v : AbsoluteValue K ℝ) {x : Vec m K} (hx : x ≠ 0) : 0 < size v x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  exact (v.pos hj).trans_le (single_le_sum (fun i _ => v.nonneg (x i)) (mem_univ j))

theorem size_smul (v : AbsoluteValue K ℝ) (c : K) (x : Vec m K) : size v (c • x) = v c * size v x := by
  simp [size,mul_sum]

theorem mass_pos (v : AbsoluteValue K ℝ) {M : Mat m K} (hm : M ≠ 0) : 0 < mass v M := by
  have existsCol : ∃ j, M.col j ≠ 0 := by by_contra! h; exact hm (Matrix.ext fun i j => congrFun (h j) i)
  obtain ⟨j,hj⟩ := existsCol
  exact (size_pos v hj).trans_le (single_le_sum (fun i _ => size_nonneg v (M.col i)) (mem_univ j))

private theorem size_mulVec (v : AbsoluteValue K ℝ) (M : Mat m K) (x : Vec m K) :
    size v (M.mulVec x) ≤ mass v M * size v x := by
  calc _ ≤ ∑ i, ∑ j, v (M i j) * v (x j) := sum_le_sum fun i _ => by
            simpa only [Matrix.mulVec,dotProduct,map_mul] using v.sum_le univ (fun j => M i j * x j)
       _ = ∑ j, size v (M.col j) * v (x j) := by rw [sum_comm]; simp only [size,sum_mul,col_apply]
       _ ≤ ∑ j, size v (M.col j) * size v x := sum_le_sum fun j _ =>
         mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => v.nonneg (x i)) (mem_univ j)) (size_nonneg ..)
       _ = _ := by rw [mass,sum_mul]

private theorem mass_mul (v : AbsoluteValue K ℝ) (A B : Mat m K) : mass v (A*B) ≤ mass v A * mass v B := by
  unfold mass; rw [mul_sum]; apply sum_le_sum; intro j _; exact size_mulVec v A (B.col j)

private def basisMat (x : I → Vec m K) {J : Finset I} (a : Fin m → J) : Mat m K := of fun i j => x (a j) i

/-- Explicit distortion bill: entries and inverse submatrices of a single
literal list only. The inverse of a singular matrix is harmless junk. -/
def cost (v : AbsoluteValue K ℝ) (J : Finset I) (x : I → Vec m K) : ℝ :=
  1 + (∑ i : J, size v (x i)) + m * ∑ a : Fin m → J, mass v (basisMat x a)⁻¹

private theorem nonneg_mass (v : AbsoluteValue K ℝ) (M : Mat m K) : 0 ≤ mass v M := sum_nonneg fun _ _ => size_nonneg ..

/-- All but `b` slots have sizes within a common factor of the matrix mass,
uniformly in the placement `M` (the exceptional slice may move). -/
theorem small_flags [NeZero m] (v : AbsoluteValue K ℝ) (J : Finset I) (x : I → Vec m K)
    (cap : Residue.HyperplaneCap K J x b) (M : Mat m K) {D : ℝ} (hD : cost v J x ≤ D) :
    (J.filter fun i => D * size v (M.mulVec (x i)) < mass v M).card ≤ b := by
  apply (card_filter_le_iff ..).mpr; intro U sub big
  obtain ⟨a,ha,ind⟩ := basis_of_over_cap cap sub big
  let k (j : Fin m) : J := ⟨a j,sub (ha j)⟩
  let B := basisMat x k
  have bu : IsUnit B := linearIndependent_cols_iff_isUnit.mp ind
  have invb := (isUnit_iff_isUnit_det B).mp bu
  obtain ⟨j,hj⟩ : ∃ j, ∀ i, size v (M.mulVec (x (a i))) ≤ size v (M.mulVec (x (a j))) := by
    obtain ⟨j,_,h⟩ := univ.exists_max_image (fun i => size v (M.mulVec (x (a i)))) univ_nonempty
    exact ⟨j,fun i => h i (mem_univ _)⟩
  refine ⟨a j,ha j,not_lt.mpr ?_⟩
  let z := size v (M.mulVec (x (a j)))
  have bound : mass v (M*B) ≤ m * z := calc
    _ ≤ ∑ _i : Fin m, z := sum_le_sum fun i _ => hj i
    _ = _ := by simp
  have bi : mass v B⁻¹ ≤ ∑ a : Fin m → J, mass v (basisMat x a)⁻¹ := single_le_sum (fun a _ => nonneg_mass v (basisMat x a)⁻¹) (mem_univ k)
  have h : (m:ℝ) * mass v B⁻¹ ≤ D := by
    apply le_trans _ hD; unfold cost; have hpos := sum_nonneg (s := univ) (fun (i : J) _ => size_nonneg v (x i)); linarith only [hpos,mul_le_mul_of_nonneg_left bi (Nat.cast_nonneg m)]
  calc mass v M = mass v ((M*B)*B⁻¹) := by rw [mul_assoc,mul_nonsing_inv B invb,mul_one]
       _ ≤ _ := mass_mul v _ _
       _ ≤ (m*z) * mass v B⁻¹ := mul_le_mul_of_nonneg_right bound (nonneg_mass ..)
       _ = (m * mass v B⁻¹) * z := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right h (size_nonneg ..)

/-- One log-width for every template in a second finite catalogue at a
fixed finite family of absolute values. A new placement may be chosen in
each chart, but it is common to its whole list. -/
theorem catalogue_flags [NeZero m] [Finite T] (C : Catalogue τ I K m) (broad : C.Broad b)
    (v : T → AbsoluteValue K ℝ) : ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ C.menu, ∀ w, ∀ M : (Mat m K)ˣ,
      ((C.slots t).filter fun i => ¬ (0 < size (v w) ((M : Mat m K).mulVec (C.col t i)) ∧
        |log (size (v w) ((M : Mat m K).mulVec (C.col t i))) - log (mass (v w) (M : Mat m K))| ≤ H)).card ≤ b := by
  obtain ⟨d,hd⟩ := Finite.bddAbove_range (fun z : C.menu × T => cost (v z.2) (C.slots z.1) (C.col z.1))
  let D := max 1 d
  have one : 1 ≤ D := le_max_left ..
  have dp : 0 < D := zero_lt_one.trans_le one
  refine ⟨log D,log_nonneg one,?_⟩
  intro t ht w M
  have bound : cost (v w) (C.slots t) (C.col t) ≤ D :=
    (hd (Set.mem_range_self ((⟨t,ht⟩ : C.menu),w))).trans (le_max_right ..)
  have hm := mass_pos (v w) M.ne_zero
  apply le_trans _ (small_flags _ _ _ (broad t ht) (M : Mat m K) bound)
  apply card_le_card; intro i hi
  obtain ⟨hi,hbad⟩ := mem_filter.mp hi
  apply mem_filter.mpr; refine ⟨hi,?_⟩; by_contra! good
  let A := size (v w) ((M : Mat m K).mulVec (C.col t i))
  have ap : 0 < A := pos_of_mul_pos_right (hm.trans_le good) dp.le
  have xle : size (v w) (C.col t i) ≤ D := by
    apply le_trans _ bound; unfold cost
    have h₁ := single_le_sum (fun (j : C.slots t) _ => size_nonneg (v w) (C.col t (j : I))) (mem_univ (⟨i,hi⟩ : C.slots t))
    have h₂ := sum_nonneg (s := univ) fun (a : Fin m → C.slots t) _ => nonneg_mass (v w) (basisMat (C.col t) a)⁻¹
    linarith only [h₁,mul_nonneg (Nat.cast_nonneg m (α := ℝ)) h₂]
  have upper := (size_mulVec (v w) (M : Mat m K) (C.col t i)).trans (mul_le_mul_of_nonneg_left xle hm.le)
  apply hbad; refine ⟨ap,abs_le.mpr ⟨?_,?_⟩⟩
  · have low := log_le_log hm good; rw [log_mul dp.ne' ap.ne'] at low; linarith
  · have up := log_le_log ap upper; rw [log_mul hm.ne' dp.ne'] at up; linarith

end
end E101.Weld.Arithmetic
