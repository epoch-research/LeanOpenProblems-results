import Submission.Proof.Work3.ZoneChart

/-! .                                                             

                                                                                  
                                                                                  
                                                                                
                                                                                 
-/

noncomputable section
namespace Erdos1083.PlaneCoords22
open BareWitness Matrix Module
open scoped RealInnerProductSpace Matrix

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {A B : ℕ}

/-- .                                                                                 -/
def blockCoords {n : ℕ} (hd : finrank ℝ E = n) : E ≃ₗ[ℝ] Vec (Fin n) :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).toBasis.equivFun

theorem blockCoords_dot {n : ℕ} (hd : finrank ℝ E = n) (x q : E) :
    blockCoords hd x ⬝ᵥ blockCoords hd q = ⟪x, q⟫ := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  change b.toBasis.equivFun x ⬝ᵥ b.toBasis.equivFun q = _
  rw [b.coe_toBasis_repr, dotProduct_comm]
  simp only [LinearEquiv.trans_apply, WithLp.coe_linearEquiv, LinearIsometryEquiv.coe_toLinearEquiv]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using b.repr.inner_map_map x q

theorem finrank_perp (L : Submodule ℝ F) (hF : finrank ℝ F = B + 1)
    (hL : finrank ℝ L = A) (hAB : A ≤ B) : finrank ℝ Lᗮ = B - A + 1 := by
  have h := L.finrank_add_finrank_orthogonal
  omega

private def negCoords (L : Submodule ℝ F) (hF : finrank ℝ F = B + 1)
    (hL : finrank ℝ L = A) (hAB : A ≤ B) : F ≃ₗ[ℝ] Vec (Fin A) × Vec (Fin (B-A+1)) :=
  L.orthogonalDecomposition.toLinearEquiv ≪≫ₗ WithLp.linearEquiv 2 ℝ (L × Lᗮ) ≪≫ₗ
    (blockCoords hL).prodCongr (blockCoords (finrank_perp L hF hL hAB))

variable (L : Submodule ℝ F) (hE : finrank ℝ E = A) (hF : finrank ℝ F = B + 1)
  (hL : finrank ℝ L = A) (hAB : A ≤ B)

/-- .                                                                                        -/
def coords : (E × F) ≃ₗ[ℝ] ZoneChart.Label (Fin A) (Fin (B-A+1)) :=
  (blockCoords hE).prodCongr (negCoords L hF hL hAB)

local notation "cL" => coords L hE hF hL hAB

theorem coords_apply (x : E × F) :
    cL x = (blockCoords hE x.1, blockCoords hL (L.orthogonalProjectionOnto x.2),
      blockCoords (finrank_perp L hF hL hAB) (Lᗮ.orthogonalProjectionOnto x.2)) := by
  simp [coords, negCoords, LinearEquiv.prodCongr_apply]

/-- .                                                                                   -/
theorem finrank_comap (S : Submodule ℝ (ZoneChart.Label (Fin A) (Fin (B-A+1)))) :
    finrank ℝ (S.comap (cL).toLinearMap) = finrank ℝ S :=
  ((cL).ofSubmodule' S).finrank_eq

theorem pos_dot (x q : E × F) : (cL x).1 ⬝ᵥ (cL q).1 = ⟪x.1, q.1⟫ :=
  blockCoords_dot hE _ _

theorem neg1_dot (x q : E × F) : (cL x).2.1 ⬝ᵥ (cL q).2.1 =
    ⟪L.orthogonalProjectionOnto x.2, L.orthogonalProjectionOnto q.2⟫ := by
  simp only [coords_apply, blockCoords_dot]

theorem neg2_dot (x q : E × F) : (cL x).2.2 ⬝ᵥ (cL q).2.2 =
    ⟪Lᗮ.orthogonalProjectionOnto x.2, Lᗮ.orthogonalProjectionOnto q.2⟫ := by
  simp only [coords_apply, blockCoords_dot]

/-- .                                                                    -/
theorem neg_dot (x q : E × F) :
    (cL x).2.1 ⬝ᵥ (cL q).2.1 + (cL x).2.2 ⬝ᵥ (cL q).2.2 = ⟪x.2, q.2⟫ := by
  rw [neg1_dot, neg2_dot]
  simpa only [WithLp.prod_inner_apply, Submodule.orthogonalDecomposition_apply, WithLp.ofLp_toLp]
    using L.orthogonalDecomposition.inner_map_map x.2 q.2

theorem pos_norm_sq (q : E × F) : (cL q).1 ⬝ᵥ (cL q).1 = ‖q.1‖ ^ 2 := by
  rw [pos_dot, real_inner_self_eq_norm_sq]

theorem neg_norm_sq (q : E × F) :
    (cL q).2.1 ⬝ᵥ (cL q).2.1 + (cL q).2.2 ⬝ᵥ (cL q).2.2 = ‖q.2‖ ^ 2 := by
  rw [neg_dot, real_inner_self_eq_norm_sq]

/-- .                                                                               -/
theorem neg1_norm_sq (q : E × F) :
    (cL q).2.1 ⬝ᵥ (cL q).2.1 = ‖L.orthogonalProjectionOnto q.2‖ ^ 2 := by
  rw [neg1_dot, real_inner_self_eq_norm_sq]

theorem neg2_norm_sq (q : E × F) :
    (cL q).2.2 ⬝ᵥ (cL q).2.2 = ‖Lᗮ.orthogonalProjectionOnto q.2‖ ^ 2 := by
  rw [neg2_dot, real_inner_self_eq_norm_sq]

theorem pos_eq_zero_iff (x : E × F) : (cL x).1 = 0 ↔ x.1 = 0 :=
  (blockCoords hE).map_eq_zero_iff

theorem neg_eq_zero_iff (x : E × F) : (cL x).2 = 0 ↔ x.2 = 0 :=
  (negCoords L hF hL hAB).map_eq_zero_iff

theorem neg1_eq_zero_iff (x : E × F) : (cL x).2.1 = 0 ↔ L.orthogonalProjectionOnto x.2 = 0 := by
  rw [coords_apply, LinearEquiv.map_eq_zero_iff]

theorem neg2_eq_zero_iff (x : E × F) : (cL x).2.2 = 0 ↔ Lᗮ.orthogonalProjectionOnto x.2 = 0 := by
  rw [coords_apply, LinearEquiv.map_eq_zero_iff]

/-- .                                                                                            -/
theorem pairing_iff (x q : E × F) :
    (cL x).1 ⬝ᵥ (cL q).1 = (cL x).2.1 ⬝ᵥ (cL q).2.1 + (cL x).2.2 ⬝ᵥ (cL q).2.2 ↔
      ⟪x.1, q.1⟫ = ⟪x.2, q.2⟫ := by rw [pos_dot, neg_dot]

theorem certificate_iff (q : E × F) :
    (cL q).1 ⬝ᵥ (cL q).1 ≤ (cL q).2.1 ⬝ᵥ (cL q).2.1 ↔ ‖q.1‖ ≤ ‖L.orthogonalProjectionOnto q.2‖ := by
  rw [pos_norm_sq, neg1_norm_sq, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem null_iff (x : E × F) :
    (cL x).1 ⬝ᵥ (cL x).1 = (cL x).2.1 ⬝ᵥ (cL x).2.1 + (cL x).2.2 ⬝ᵥ (cL x).2.2 ↔
      ‖x.1‖ = ‖x.2‖ := by
  rw [pos_norm_sq, neg_norm_sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- .                                                                                   -/
theorem pos_ne_zero_of_null (x : E × F) (hx : x ≠ 0) (hn : ‖x.1‖ = ‖x.2‖) : (cL x).1 ≠ 0 := by
  intro hz
  have h₁ := (pos_eq_zero_iff L hE hF hL hAB x).mp hz
  have h₂ : x.2 = 0 := norm_eq_zero.mp (by simpa [h₁] using hn.symm)
  exact hx (Prod.ext h₁ h₂)

end Erdos1083.PlaneCoords22
