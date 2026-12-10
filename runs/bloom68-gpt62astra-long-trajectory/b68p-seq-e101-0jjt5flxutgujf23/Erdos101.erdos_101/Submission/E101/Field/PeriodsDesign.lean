import Submission.E101.Field.PeriodsRank

/-! # Scalar block-design version, without any time-spacing hypothesis

For the two interpolation equations with base `0,1`, undo the wire scales,
then clear the base speed difference. These are exactly the rows omitting
`3,2` of the offset matrix. At every incident wire some entry has magnitude
at least the port gap. A pair of different wires overlaps in at most two
scalar rows per shared mark. Thus no spacing of marks on a wire and no bound
on the *normalized* coefficients or units is necessary for this first rank.
-/
namespace E101.Periods.Design
open Matrix Module Submodule LinearMap Finset Gauge
noncomputable section
variable {S W : Type*} (L : S → Fin 4 ↪ W) (v : W → ℝ)

private def omitted : Fin 2 ↪ Fin 4 := ⟨![3,2],by decide⟩

def rows : Matrix (S × Fin 2) W ℝ := fun r => Gram.siteWeights L v (r.1,omitted r.2)

private theorem charge {Δ : ℝ} (hd : 0 ≤ Δ) (p : S)
    (hp : ∀ a b, a ≠ b → Δ ≤ |v (L p a)-v (L p b)|) (a : Fin 4) :
    Δ^2 ≤ ∑ o, (rows L v (p,o) (L p a))^2 := by
  have coeff : ∃ o : Fin 2, Δ ≤ |Gram.tripleWeights (v ∘ L p) (omitted o) a| := by
    fin_cases a
    · exact ⟨0,hp 2 1 (by decide)⟩
    · exact ⟨0,hp 0 2 (by decide)⟩
    · exact ⟨0,hp 1 0 (by decide)⟩
    · exact ⟨1,hp 1 0 (by decide)⟩
  obtain ⟨o,ho⟩ := coeff
  apply le_trans _ (single_le_sum (f := fun o => (rows L v (p,o) (L p a))^2) (fun _ _ => sq_nonneg _) (mem_univ o))
  simpa only [rows,Gram.siteWeights_on,sq_abs] using pow_le_pow_left₀ hd ho 2

variable [Fintype S] [DecidableEq S] [Fintype W]

/-- Budget for the two scalar rows, with explicit minimum degree and pair reuse. -/
theorem gram_budget {k Δ V : ℝ} {μ : ℕ} (hk : 0 ≤ k) (hd : 0 ≤ Δ) (hV : 0 ≤ V)
    (vel : ∀ i, |v i| ≤ V) (port : ∀ p a b, a ≠ b → Δ ≤ |v (L p a)-v (L p b)|)
    (deg : ∀ i, k ≤ ((Gram.marks L i).card : ℝ)) (pair : ∀ i j, i ≠ j → (Gram.marks L i ∩ Gram.marks L j).card ≤ μ) :
    (Gram.nullity (rows L v) : ℝ) * (k * Δ^2)^2 ≤ (Fintype.card W : ℝ)^2 * (μ * (2*(2*V)^2))^2 := by
  classical
  let J := rows L v
  let G := Jᵀ * J
  let D := diagonal G.diag
  have diag (i) : k * Δ^2 ≤ G i i := by
    calc
      _ ≤ ((Gram.marks L i).card : ℝ) * Δ^2 := mul_le_mul_of_nonneg_right (deg i) (sq_nonneg _)
      _ = ∑ _p ∈ Gram.marks L i, Δ^2 := by simp
      _ ≤ ∑ p ∈ Gram.marks L i, ∑ o, (J (p,o) i)^2 := sum_le_sum fun p hp => by
        obtain ⟨a,rfl⟩ := (Gram.mem_marks L).mp hp; exact charge L v hd p (port p) a
      _ ≤ ∑ p, ∑ o, (J (p,o) i)^2 := sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
      _ = _ := by simp [G,mul_apply,Fintype.sum_prod_type,sq]
  have coerce (x : W → ℝ) : k * Δ^2 * (∑ i, x i^2) ≤ x ⬝ᵥ (D *ᵥ x) := by
    rw [mul_sum]; apply sum_le_sum; intro i _; rw [mulVec_diagonal]
    exact (mul_le_mul_of_nonneg_right (diag i) (sq_nonneg _)).trans_eq (by dsimp [Matrix.diag]; ring)
  apply Gram.nullity_mul_sq_le_entries J D (G-D) (mul_nonneg hk (sq_nonneg _)) (by dsimp [G]; abel) (Gram.coercive_of_quadratic _ coerce)
  intro i j
  by_cases h : i = j
  · subst j; simp [D,Matrix.diag]; positivity
  · simp only [D,Matrix.sub_apply,diagonal_apply_ne _ h,sub_zero,G,mul_apply,transpose_apply]
    let e := (Function.Embedding.refl S).prodMap omitted
    calc
      _ ≤ ∑ r, |J r i * J r j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, |Gram.siteWeights L v r i * Gram.siteWeights L v r j| :=
        Gram.sum_embedding_le e (fun r => |Gram.siteWeights L v r i * Gram.siteWeights L v r j|) (fun _ => abs_nonneg _)
      _ ≤ _ := (Gram.site_overlap_le L v hV vel h).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pair i j h)) (by positivity))

variable {D : Drawing W S} {K : Subfield ℝ}

omit [Fintype S] [DecidableEq S] in
/-- Same lift as in the physical Gram proof, read in just the two offset
rows. The inverse wire scaling is injective even for extreme path units. -/
theorem interp_le_rows (N : Scale K D) : finrank K (ker N.interp.mulVecLin) ≤ Gram.nullity (rows D.wire D.v) := by
  let F : (W → ℝ) →ₗ[ℝ] (W → ℝ) := (funLeft ℝ ℝ fun i : W => (i,(0 : Fin 2))).comp N.offsetLift
  have inj : Function.Injective F := fun x y e => funext fun i => (div_left_inj' (N.pos i).ne').mp (congrFun e i)
  apply N.interp_nullity_le_of_lift F inj
  intro x hx
  have H : Gram.fourJacobian D.wire D.v (fun p => (D.pos p).1) *ᵥ (N.offsetLift x) = 0 := N.offsetLift_mem hx
  funext ⟨p,o⟩
  have eqn := congrFun H (p,omitted o)
  rw [Gram.fourJacobian,Gram.affineRows_mulVec] at eqn
  change (∑ i, Gram.siteWeights D.wire D.v (p,omitted o) i * (x i/N.u i)) = 0
  simpa only [Pi.zero_apply,Scale.offsetLift,LinearMap.coe_mk,AddHom.coe_mk,if_true,if_false,one_ne_zero,mul_zero,add_zero] using eqn

/-- Crop-uniform public rank bound from degree and pair uniqueness only,
in separated bounded ports. `Scale.span_le_interp` applies to *any*
vector-valued numerator satisfying these very two equations over `K`. -/
theorem crop_rank (N : Scale K D) {B θ R Δ V : ℝ} (hR : 0 < R) (ht : 0 < θ) (hd : 0 < Δ) (hV : 0 ≤ V)
    (width : (Fintype.card W : ℝ) ≤ B*R) (vel : ∀ i, |D.v i| ≤ V)
    (port : ∀ p a b, a ≠ b → Δ ≤ |D.v (D.wire p a)-D.v (D.wire p b)|)
    (deg : ∀ i, θ*R ≤ ((Gram.marks D.wire i).card : ℝ))
    (pair : ∀ i j, i ≠ j → (Gram.marks D.wire i ∩ Gram.marks D.wire j).card ≤ 1) :
    (finrank K (ker N.interp.mulVecLin) : ℝ) ≤ (B*(2*(2*V)^2)/(θ*Δ^2))^2 := by
  have H := gram_budget D.wire D.v (mul_nonneg ht.le hR.le) hd.le hV vel port deg pair
  apply (Nat.cast_le.mpr (interp_le_rows N)).trans
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos (mul_pos ht (sq_pos_of_pos hd)))]
  apply le_of_mul_le_mul_right (a := R^2) _ (sq_pos_of_pos hR)
  calc
    _ = (Gram.nullity (rows D.wire D.v) : ℝ) * (θ*R*Δ^2)^2 := by ring
    _ ≤ (Fintype.card W : ℝ)^2 * (2*(2*V)^2)^2 := by simpa using H
    _ ≤ (B*R)^2 * (2*(2*V)^2)^2 := by gcongr
    _ = _ := by ring

end
end E101.Periods.Design
