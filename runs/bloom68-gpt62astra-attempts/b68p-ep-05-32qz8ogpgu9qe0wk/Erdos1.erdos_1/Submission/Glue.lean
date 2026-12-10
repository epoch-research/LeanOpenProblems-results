import Submission.PackingDefs

/-! # Iterating marked packings

Each outer coordinate receives the sum of one inner block. The correction
from the outer matrix is inserted only at that block's marked input, so the
inner marked test applies even when the correction is not integral.
-/

namespace E1

open scoped Matrix Kronecker

section Glue

variable {G N : Type*} [Fintype G] [Fintype N] [DecidableEq G] [DecidableEq N]

private def blockSum (x : G × N → ℚ) (i : G) : ℚ := ∑ j, x (i, j)

/-- Read out the sum in each block. -/
private def sumProj : Matrix G (G × N) ℚ := fun i p => if p.1 = i then 1 else 0

/-- Insert an outer vector at the marked entries of the blocks. -/
private def markIncl (m : N) : Matrix (G × N) G ℚ :=
  fun p i => if p.2 = m then (1 : Matrix G G ℚ) p.1 i else 0

omit [DecidableEq N] in
private theorem sumProj_mulVec (x : G × N → ℚ) : sumProj *ᵥ x = blockSum x := by
  funext i
  simp [sumProj, blockSum, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, ite_mul]

omit [Fintype N] in
private theorem markIncl_mulVec (m : N) (w : G → ℚ) (i : G) (j : N) :
    (markIncl m *ᵥ w) (i, j) = if j = m then w i else 0 := by
  by_cases hj : j = m <;> simp [markIncl, hj, Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul]

private theorem sumProj_markIncl (m : N) :
    sumProj (G := G) (N := N) * markIncl (G := G) m = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  funext i
  simp only [← Matrix.mulVec_mulVec, sumProj_mulVec, blockSum, markIncl_mulVec, Matrix.one_mulVec]
  simp

omit [DecidableEq N] in
private theorem copy_mulVec (C : Matrix N N ℚ) (x : G × N → ℚ) (i : G) (j : N) :
    (((1 : Matrix G G ℚ) ⊗ₖ C) *ᵥ x) (i, j) = (C *ᵥ fun k => x (i, k)) j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.one_apply, ite_mul]

private def glue (A : Matrix G G ℚ) (C : Matrix N N ℚ) (m : N) : Matrix (G × N) (G × N) ℚ :=
  ((1 : Matrix G G ℚ) ⊗ₖ C) * (1 + markIncl (G := G) m * (A - 1) * sumProj (G := G) (N := N))

/-- The input to a copy of the inner matrix. -/
private def shiftedBlock (A : Matrix G G ℚ) (m : N) (x : G × N → ℚ) (i : G) (j : N) : ℚ :=
  x (i, j) + if j = m then (A *ᵥ blockSum x) i - blockSum x i else 0

private theorem glue_mulVec (A : Matrix G G ℚ) (C : Matrix N N ℚ) (m : N) (x : G × N → ℚ)
    (i : G) (j : N) :
    (glue A C m *ᵥ x) (i, j) = (C *ᵥ shiftedBlock A m x i) j := by
  simp only [glue, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, sumProj_mulVec,
    copy_mulVec, Pi.add_apply, markIncl_mulVec, Matrix.sub_mulVec, Pi.sub_apply]
  rfl

omit [DecidableEq G] in
private theorem sum_shiftedBlock (A : Matrix G G ℚ) (m : N) (x : G × N → ℚ) (i : G) :
    ∑ j, shiftedBlock A m x i j = (A *ᵥ blockSum x) i := by
  simp [shiftedBlock, Finset.sum_add_distrib, blockSum]

private theorem glue_det (A : Matrix G G ℚ) (C : Matrix N N ℚ) (m : N) :
    (glue A C m).det = C.det ^ Fintype.card G * A.det := by
  rw [glue, Matrix.det_mul, Matrix.det_kronecker, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc,
    sumProj_markIncl, Matrix.one_mul]
  simp

/-- Inner marked tests put the vector of outer outputs in the open cube. -/
private theorem outer_bounds {A : Matrix G G ℚ} {C : Matrix N N ℚ} {m : N} (hC : Marked C m)
    {x : G × N → ℚ} (hint : ∀ i j, j ≠ m → ∃ z : ℤ, x (i, j) = (z : ℚ))
    (hcube : ∀ p, |(glue A C m *ᵥ x) p| < 1) (i : G) : |(A *ᵥ blockSum x) i| < 1 := by
  rw [← sum_shiftedBlock A m x i]
  apply hC
  · intro j hj
    simpa [shiftedBlock, hj] using hint i j hj
  · intro j
    simpa only [glue_mulVec] using hcube (i, j)

private theorem glue_marked {A : Matrix G G ℚ} {C : Matrix N N ℚ} {a : G} {m : N}
    (hA : Marked A a) (hC : Marked C m) : Marked (glue A C m) (a, m) := by
  intro x hint hcube
  rw [Fintype.sum_prod_type]
  apply hA (blockSum x)
  · intro i hi
    choose z hz using fun j => hint (i, j) (fun h => hi (congrArg Prod.fst h))
    exact ⟨∑ j, z j, by simp [blockSum, hz]⟩
  · apply outer_bounds hC _ hcube
    intro i j hj
    exact hint (i, j) (fun h => hj (congrArg Prod.snd h))

private theorem glue_packed {A : Matrix G G ℚ} {C : Matrix N N ℚ} {m : N}
    (hA : Packed A) (hC : Packed C) (hm : Marked C m) : Packed (glue A C m) := by
  intro z hcube
  let w : G → ℤ := fun i => ∑ j, z (i, j)
  have hcast : (fun i => (w i : ℚ)) = blockSum (fun p => (z p : ℚ)) := by
    funext i
    simp [w, blockSum]
  have hw : w = 0 := hA w (by
    rw [hcast]
    exact outer_bounds hm (fun i j _ => ⟨z (i, j), rfl⟩) hcube)
  have hs : blockSum (fun p => (z p : ℚ)) = 0 := by
    rw [← hcast, hw]
    funext i
    simp
  have hshift (i : G) : shiftedBlock A m (fun p => (z p : ℚ)) i = fun k => (z (i, k) : ℚ) := by
    funext k
    simp [shiftedBlock, hs]
  funext ⟨i, j⟩
  apply congrFun (hC (fun k => z (i, k)) ?_) j
  intro k
  simpa only [glue_mulVec, hshift] using hcube (i, k)

omit [DecidableEq N] in
private theorem sum_mulVec {C : Matrix N N ℚ} {s : ℚ} (hc : ColSum C s) (v : N → ℚ) :
    ∑ i, (C *ᵥ v) i = s * ∑ j, v j := by
  calc
    ∑ i, (C *ᵥ v) i = ∑ j, ∑ i, C i j * v j := Finset.sum_comm
    _ = ∑ j, s * v j := Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hc j]
    _ = _ := (Finset.mul_sum ..).symm

private theorem glue_colSum {A : Matrix G G ℚ} {C : Matrix N N ℚ} {s t : ℚ}
    (hA : ColSum A t) (hC : ColSum C s) (m : N) : ColSum (glue A C m) (s * t) := by
  have action (x : G × N → ℚ) : ∑ p, (glue A C m *ᵥ x) p = (s * t) * ∑ p, x p := by
    simp only [Fintype.sum_prod_type, glue_mulVec, sum_mulVec hC, sum_shiftedBlock]
    rw [← Finset.mul_sum, sum_mulVec hA, mul_assoc]
    rfl
  intro k
  simpa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] using action (Pi.single k 1)

end Glue

/-- Transport a packing from any finite marked index type to the prescribed `Fin` type. -/
private theorem hasPacking_of_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℚ} {m : ι} {s e : ℚ} (hp : Packed D) (hm : Marked D m) (hc : ColSum D s)
    (hd : 0 < D.det) (hb : D.det < 1 + e) : HasPacking s e := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨m⟩
  let n := Fintype.card ι - 1
  let f : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by dsimp [n]; omega)
  have action (x : Fin (n + 1) → ℚ) (i : ι) :
      (Matrix.reindex f f D *ᵥ x) (f i) = (D *ᵥ (x ∘ f)) i := by
    simp [Matrix.submatrix_mulVec_equiv]
  refine ⟨n, Matrix.reindex f f D, f m, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hcube
    have hz : (fun i => z (f i)) = 0 := hp _ (fun i => by
      simpa only [action, Function.comp_def] using hcube (f i))
    funext j
    simpa using congrFun hz (f.symm j)
  · intro x hint hcube
    rw [← f.sum_comp x]
    exact hm (x ∘ f) (fun i hi => hint (f i) (f.injective.ne hi))
      (fun i => by rw [← action]; exact hcube (f i))
  · intro j
    exact (f.symm.sum_comp (fun i => D i (f.symm j))).trans (hc _)
  · rwa [Matrix.det_reindex_self]
  · rwa [Matrix.det_reindex_self]

private theorem identity_packing (e : ℚ) (he : 0 < e) : HasPacking 1 e := by
  refine ⟨0, (1 : Matrix (Fin 1) (Fin 1) ℚ), 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    funext i
    apply Int.abs_lt_one_iff.mp
    have hi : |(z i : ℚ)| < 1 := by simpa only [Matrix.one_mulVec] using hz i
    exact_mod_cast hi
  · intro x _ hx
    rw [Fin.sum_univ_one (f := x)]
    simpa only [Matrix.one_mulVec] using hx 0
  · intro j
    simp [Matrix.one_apply, Subsingleton.elim (α := Fin 1) j 0]
  · simp
  · simpa using he

/-- For the fixed outer dimension, a sufficiently small positive rational inner
error still leaves the product determinant below the desired upper bound. -/
private theorem inner_tolerance (g : ℕ) {d b : ℚ} (hb : d < b) :
    ∃ δ : ℚ, 0 < δ ∧ (1 + δ) ^ g * d < b := by
  have hcont : ContinuousAt (fun δ : ℚ => (1 + δ) ^ g * d) 0 := by fun_prop
  apply Filter.Eventually.exists_gt
  exact hcont.eventually_lt continuousAt_const (by simpa using hb)

/-- Iterate the marked glue, choosing the inner tolerance after fixing the outer packing. -/
theorem iterPacking (outer : ∀ e : ℚ, 0 < e → HasPacking (3 / 2) e)
    (h : ℕ) (e : ℚ) (he : 0 < e) : HasPacking ((3 / 2) ^ h) e := by
  induction h generalizing e with
  | zero => simpa using identity_packing e he
  | succ h ih =>
    obtain ⟨g, A, a, hAp, hAm, hAs, hAd, hAb⟩ := outer (e / 2) (by positivity)
    obtain ⟨δ, hδ, hb⟩ := inner_tolerance (g + 1) (show A.det < 1 + e by linarith)
    obtain ⟨n, C, m, hCp, hCm, hCs, hCd, hCb⟩ := ih δ hδ
    rw [pow_succ]
    apply hasPacking_of_matrix (glue_packed hAp hCp hCm) (glue_marked hAm hCm)
      (glue_colSum hAs hCs m)
    · rw [glue_det]
      positivity
    · rw [glue_det, Fintype.card_fin]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCd.le hCb.le _) hAd.le) hb

end E1
