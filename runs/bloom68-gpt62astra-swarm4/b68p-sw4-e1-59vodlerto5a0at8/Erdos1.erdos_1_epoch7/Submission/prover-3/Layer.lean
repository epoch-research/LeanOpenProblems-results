import FormalConjecturesUtil

/-!
# Iterating the odd-cycle lattice splitter

The intermediate change to each block consists of adding only to its last row so that its new sum
is the prescribed coordinate of the outer image. The determinant of this change is that of the
outer matrix, by the rectangular determinant identity `det (1 + A*B) = det (1 + B*A)`.
-/

namespace ErdosSplit

open Matrix Finset Filter
open scoped Matrix Topology

private def RowSum (I J : Type) [DecidableEq I] : Matrix I (J × I) ℚ :=
  of fun i v ↦ if i = v.2 then 1 else 0

private def LastRow (I : Type) [DecidableEq I] {J : Type} [DecidableEq J] (l : J) :
    Matrix (J × I) I ℚ := of fun v i ↦ if v.1 = l ∧ v.2 = i then 1 else 0

private def Middle {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I]
    (l : J) (Q : Matrix I I ℚ) : Matrix (J × I) (J × I) ℚ :=
  1 + LastRow I l * (Q - 1) * RowSum I J

private def Cycle {J : Type} [DecidableEq J] (p : Equiv.Perm J) : Matrix J J ℚ :=
  1 + (1 / 2 : ℚ) • p.permMatrix ℚ

private def Layer {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (l : J) (p : Equiv.Perm J) (Q : Matrix I I ℚ) : Matrix (J × I) (J × I) ℚ :=
  blockDiagonal (fun _ : I ↦ Cycle p) * Middle l Q

section matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma row_mul_last (l : J) : RowSum I J * LastRow I l = 1 := by
  ext i j
  simp [mul_apply, Fintype.sum_prod_type, RowSum, LastRow, Matrix.one_apply, mul_ite, ite_and,
    Finset.sum_ite_irrel]

private lemma det_layer (l : J) (p : Equiv.Perm J) (Q : Matrix I I ℚ) :
    (Layer l p Q).det = (Cycle p).det ^ Fintype.card I * Q.det := by
  simp only [Layer, Matrix.det_mul, det_blockDiagonal, Finset.prod_const, card_univ]
  congr 1
  rw [Middle, det_one_add_mul_comm, ← Matrix.mul_assoc, row_mul_last, Matrix.one_mul]
  congr 1; abel

omit [DecidableEq J] in
private lemma rowSum_apply (x : J × I → ℚ) (i : I) :
    ((RowSum I J) *ᵥ x) i = ∑ j, x (j,i) := by
  simp [mulVec, dotProduct, RowSum, Fintype.sum_prod_type, ite_mul]

omit [Fintype J] in
private lemma lastRow_apply (l : J) (y : I → ℚ) (j : J) (i : I) :
    ((LastRow I l) *ᵥ y) (j,i) = if j=l then y i else 0 := by
  by_cases h : j=l <;> simp [mulVec, dotProduct, LastRow, h, ite_mul]

private lemma middle_apply (l : J) (Q : Matrix I I ℚ) (x : J × I → ℚ) (j : J) (i : I) :
    (Middle l Q *ᵥ x) (j,i) = x (j,i) +
      if j=l then (Q *ᵥ (RowSum I J *ᵥ x)) i - (RowSum I J *ᵥ x) i else 0 := by
  simp [Middle, Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, lastRow_apply]

private lemma middle_sum (l : J) (Q : Matrix I I ℚ) (x : J × I → ℚ) (i : I) :
    ∑ j, (Middle l Q *ᵥ x) (j,i) = (Q *ᵥ (RowSum I J *ᵥ x)) i := by
  simp [middle_apply, Finset.sum_add_distrib, rowSum_apply]

private lemma block_cycle_apply (p : Equiv.Perm J) (x : J × I → ℚ) (j : J) (i : I) :
    ((blockDiagonal fun _ : I ↦ Cycle p) *ᵥ x) (j,i) = x (j,i) + (1/2 : ℚ) * x (p j,i) := by
  have he : ((blockDiagonal fun _ : I ↦ Cycle p) *ᵥ x) (j,i) =
      ((Cycle p) *ᵥ (fun j' ↦ x (j',i))) j := by
    simp [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]
  rw [he, Cycle, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.permMatrix_mulVec]
  rfl

private lemma layer_sum (l : J) (p : Equiv.Perm J) (Q : Matrix I I ℚ) (lam : ℚ)
    (hQ : ∀ v, ∑ i, (Q *ᵥ v) i = lam * ∑ i, v i) (x : J × I → ℚ) :
    ∑ ij, (Layer l p Q *ᵥ x) ij = ((1+(1/2 : ℚ))*lam) * ∑ ij, x ij := by
  rw [Fintype.sum_prod_type_right]
  simp_rw [Layer, ← Matrix.mulVec_mulVec, block_cycle_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hf (i : I) : ∑ j, (Middle l Q *ᵥ x) (p j,i) = ∑ j, (Middle l Q *ᵥ x) (j,i) :=
    Equiv.sum_comp p (fun j ↦ (Middle l Q *ᵥ x) (j,i))
  simp_rw [hf, middle_sum, hQ, rowSum_apply]
  rw [Fintype.sum_prod_type_right x]
  ring

end matrix

private structure Pack (I : Type) [Fintype I] [DecidableEq I] where
  Q : Matrix I I ℚ
  lam : ℚ
  lam_pos : 0 < lam
  det_pos : 0 < Q.det
  col_sum : ∀ v, ∑ i, (Q *ᵥ v) i = lam * ∑ i, v i
  admiss : ∀ z : I → ℤ, (∑ i, z i) = 0 → (∀ i, |(Q *ᵥ (fun k ↦ (z k : ℚ))) i| < 1) → z=0

/-- The two local inputs about odd cycles, as arguments to the iteration theorem below. -/
abbrev SmallCycleStatement :=
  ∀ {r : ℕ} (u : Fin (2*r+1) → ℚ), (∀ i : Fin (2*r), ∃ k : ℤ, u i.castSucc = k) →
    (∀ i, |u i + (1/2:ℚ) * u (finRotate (2*r+1) i)| < 1) →
      |∑ i, u i| < 1 ∧ ((∑ i, u i) = 0 → u = 0)

abbrev DetCycleStatement := ∀ {r : ℕ},
  (1 + (1/2:ℚ) • (finRotate (2*r+1)).permMatrix ℚ).det = 1 + (1/2:ℚ)^(2*r+1)

private def grow (small : SmallCycleStatement) (detCycle : DetCycleStatement)
    {I : Type} [Fintype I] [DecidableEq I] (P : Pack I) (r : ℕ) :
    Pack (Fin (2*r+1) × I) where
  Q := Layer (Fin.last _) (finRotate _) P.Q
  lam := (1+(1/2:ℚ)) * P.lam
  lam_pos := by have := P.lam_pos; positivity
  det_pos := by
    rw [det_layer, Cycle, detCycle (r := r)]
    have := P.det_pos
    positivity
  col_sum := layer_sum _ _ _ _ P.col_sum
  admiss := by
    intro z hzs hz
    let x : Fin (2*r+1) × I → ℚ := fun v ↦ z v
    let h : I → ℤ := fun i ↦ ∑ j, z (j,i)
    let u : I → Fin (2*r+1) → ℚ := fun i j ↦ (Middle (Fin.last _) P.Q *ᵥ x) (j,i)
    have hcast : RowSum I (Fin (2*r+1)) *ᵥ x = fun i ↦ (h i : ℚ) := by
      ext i; simp [rowSum_apply, x, h]
    have hu (i : I) : |∑ j, u i j| < 1 ∧ ((∑ j, u i j) = 0 → u i = 0) := by
      apply small
      · intro j
        refine ⟨z (j.castSucc, i), ?_⟩
        simp [u, middle_apply, Fin.castSucc_ne_last, x]
      · intro j
        simpa only [x, u, Layer, ← Matrix.mulVec_mulVec, block_cycle_apply] using hz (j,i)
    have hs (i : I) : ∑ j, u i j = (P.Q *ᵥ fun k ↦ (h k : ℚ)) i := by
      rw [← hcast, ← middle_sum (Fin.last _)]
    have hh : h = 0 := by
      apply P.admiss
      · simpa [h, Fintype.sum_prod_type_right] using hzs
      · intro i; rw [← hs]; exact (hu i).1
    have hu0 (i : I) : u i = 0 := by
      apply (hu i).2; rw [hs, hh]; simp [mulVec, dotProduct]
    have hcast0 : RowSum I (Fin (2*r+1)) *ᵥ x = 0 := by ext; simp [hcast, hh]
    funext ⟨j,i⟩
    have hzero := congr_fun (hu0 i) j
    simp [u, middle_apply, hcast0, x] at hzero
    exact hzero

private theorem grow_det (small : SmallCycleStatement) (detCycle : DetCycleStatement)
    {I : Type} [Fintype I] [DecidableEq I] (P : Pack I) (r : ℕ) :
    (grow small detCycle P r).Q.det = (1+(1/2:ℚ)^(2*r+1))^(Fintype.card I) * P.Q.det := by
  change (Layer _ _ _).det = _
  rw [det_layer, Cycle, detCycle]

private def initPack : Pack (Fin 1) where
  Q := 1
  lam := 1
  lam_pos := by simp
  det_pos := by simp
  col_sum := by simp
  admiss := by simp +contextual [funext_iff, Fin.forall_fin_one]

private theorem exists_width (m : ℕ) : ∃ r : ℕ, (1+(1/2:ℚ)^(2*r+1))^m ≤ 9/8 := by
  have h₀ : Tendsto (fun n : ℕ ↦ (1/2:ℚ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₁ : Tendsto (fun n : ℕ ↦ (1+(1/2:ℚ)^n)^m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℚ)) |>.add h₀).pow m
  have hev := (tendsto_order.mp h₁).2 (9/8) (by norm_num)
  obtain ⟨R,hR⟩ := eventually_atTop.mp hev
  exact ⟨R,(hR _ (by omega)).le⟩

private theorem exists_iter (small : SmallCycleStatement) (detCycle : DetCycleStatement) (n : ℕ) :
    ∃ (I : Type) (_ : Nonempty I) (_ : Fintype I) (_ : DecidableEq I) (P : Pack I),
      P.Q.det ≤ (3/4:ℚ)^n * P.lam := by
  induction n with
  | zero => exact ⟨Fin 1, inferInstance, inferInstance, inferInstance, initPack, by simp [initPack]⟩
  | succ n ih =>
    obtain ⟨I,hn,hf,hd,P,hP⟩ := ih
    obtain ⟨r,hr⟩ := exists_width (Fintype.card I)
    refine ⟨Fin (2*r+1) × I, inferInstance, inferInstance, inferInstance,
      grow small detCycle P r, ?_⟩
    rw [grow_det]; change _ ≤ _ * ((1+(1/2:ℚ))*P.lam)
    calc _ ≤ (9/8) * P.Q.det := mul_le_mul_of_nonneg_right hr P.det_pos.le
         _ ≤ (9/8) * ((3/4:ℚ)^n * P.lam) := by gcongr
         _ = _ := by rw [pow_succ]; ring

/-- Iterated odd-cycle splitting gives admissible rational matrices whose normalized determinant is
arbitrarily small. -/
theorem matrices (small : SmallCycleStatement) (detCycle : DetCycleStatement)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (d : ℕ) (Q : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (lam : ℚ),
      0 < Q.det ∧ (Q.det : ℝ) < ε * (lam : ℝ) ∧ 0 < lam ∧
      (∀ j, ∑ i, Q i j = lam) ∧
      ∀ z : Fin (d+1) → ℤ, (∑ i, z i) = 0 → (∀ i, |(Q *ᵥ (fun k ↦ (z k : ℚ))) i| < 1) → z = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ (3/4:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hlim).2 ε hε).exists
  obtain ⟨I,hnon,hfin,hdec,P,hP⟩ := exists_iter small detCycle n
  let d := Fintype.card I - 1
  have hd : Fintype.card I = d+1 := by
    have hp : 0 < Fintype.card I := Fintype.card_pos
    dsimp [d]; omega
  let e : Fin (d+1) ≃ I := (finCongr hd.symm).trans (Fintype.equivFin I).symm
  refine ⟨d, P.Q.submatrix e e, P.lam, ?_, ?_, P.lam_pos, ?_, ?_⟩
  · rw [det_submatrix_equiv_self]; exact P.det_pos
  · rw [det_submatrix_equiv_self]
    have hP' : (P.Q.det : ℝ) ≤ (3/4:ℝ)^n * (P.lam:ℝ) := by
      have hh : (P.Q.det : ℝ) ≤ (((3/4:ℚ)^n * P.lam : ℚ) : ℝ) := by exact_mod_cast hP
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using hh
    exact hP'.trans_lt <| mul_lt_mul_of_pos_right hn (by exact_mod_cast P.lam_pos)
  · intro j
    simp only [submatrix_apply]
    rw [Equiv.sum_comp e (fun i ↦ P.Q i (e j))]
    simpa using P.col_sum (Pi.single (e j) 1)
  · intro z hsum hsmall
    have hz : z ∘ e.symm = 0 := by
      apply P.admiss
      · simpa [Function.comp_def, Equiv.sum_comp] using (Equiv.sum_comp e.symm z).trans hsum
      · intro i
        simpa [submatrix_mulVec_equiv, Function.comp_def] using hsmall (e.symm i)
    funext i
    simpa using congr_fun hz (e i)

end ErdosSplit
