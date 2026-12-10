import Submission.E101.Weld.TileClient

/-! # Placement-independent tests for literal arithmetic catalogues

These are arithmetic interfaces, not new tile or crop laws.  The field
trace and local reduction calculi are shared with the finite geometric weld.
Neither of the two placements in `opposite_lists` has to be an integral
matrix as written. -/
namespace E101.Weld.Arithmetic
open Finset Matrix Function Local SubfieldTest IsDedekindDomain
open scoped Classical NumberField
noncomputable section
variable {K L Γ I τ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {m b : ℕ}

/-- Either the *entire* forms agree, or at most `m*b` slots on this
source list land in the target form. Repeated rays count with multiplicity. -/
theorem form_test [NeZero m] (φ : K →+* L) (M : (Mat m L)ˣ) (J : Finset I) (x : I → Vec m K)
    (cap : Residue.HyperplaneCap K J x b) :
    (M : Mat m L).mulVec '' {q | Rational φ q} = {q | Rational φ q} ∨
      (J.filter fun i => Rational φ ((M : Mat m L).mulVec (φ ∘ x i))).card ≤ m*b := by
  rcases all_or_cover φ M with same | ⟨f,hf,cover⟩
  · exact Or.inl (same.form_eq φ)
  · right
    let cuts (j : Fin m) := J.filter fun i => f j (x i) = 0
    have sub : (J.filter fun i => Rational φ ((M : Mat m L).mulVec (φ ∘ x i))) ⊆ univ.biUnion cuts := by
      intro i hi; obtain ⟨hi,test⟩ := mem_filter.mp hi
      obtain ⟨j,hj⟩ := cover _ test
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hi,hj⟩⟩
    calc _ ≤ ∑ j, (cuts j).card := (card_le_card sub).trans card_biUnion_le
         _ ≤ ∑ _j : Fin m, b := sum_le_sum fun j _ => cap _ (hf j)
         _ = _ := by simp

variable {v : Valuation K Γ} {M : Mat m K}

/-- For **any** normalization with nonzero reduction, lattice-class match
is equivalent to full residual rank, not a determinant-only size condition. -/
theorem match_iff_surjective [NeZero m] (B : Normal v M) : Match v M ↔ Surjective B.T := by
  refine ⟨?_,B.match_of_surj⟩
  rintro ⟨c,hc,U,hu,eqn⟩
  let a (q : Fin m × Fin m) := U q.1 q.2
  let b (q : Fin m × Fin m) := B.integral q.1 q.2
  have ur := hu.map (red v).mapMatrix
  have ua : red v ∘ a ≠ 0 := fun h => ur.ne_zero (Matrix.ext fun i j => congrFun h (i,j))
  have ub : red v ∘ b ≠ 0 := fun h => B.survives (Matrix.ext fun i j => congrFun h (i,j))
  obtain ⟨s,hs,eq⟩ := parallel_reduce v ua ub (c := B.scale/c) (fun ⟨i,j⟩ => by
    have e := congrFun (congrFun eqn i) j; have e' := congrFun (congrFun B.eqn i) j
    change (U i j : K) = c * _ at e; change (B.integral i j : K) = B.scale * _ at e'
    change (B.integral i j : K) = _ * (U i j : K); rw [e,e']; field_simp)
  have e : B.integral.map (red v) = s • U.map (red v) := Matrix.ext fun i j => congrFun eq (i,j)
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  rw [e,Matrix.isUnit_iff_isUnit_det,det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hs)).mul ((Matrix.isUnit_iff_isUnit_det _).mp ur)

/-- The actual target representative is arbitrary on each ray. There is
no condition on its normalized reduction on a source kernel flag. -/
theorem list_test (U : (Mat m K)ˣ) [NeZero m] (J : Finset I) (x y : I → Vec m K)
    (clean : Clean v J x) (cap : Residue.HyperplaneCap K J x b)
    (place : ∀ i ∈ J, y i ≠ 0 ∧ ∃ d : K, y i = d • (U : Mat m K).mulVec (x i))
    (H : Submodule (F v) (Vec m (F v))) :
    (J.filter fun i => decide (project v (y i) ∈ H) ≠ Residue.sign (normalGL v U).T H).card ≤ b := by
  apply Residue.all_few_of_projective_compat _ (clean.cap cap) _ (normalGL v U).nonzero
  intro i hi surv
  obtain ⟨hn,d,place⟩ := place i hi
  rw [project,dif_neg hn]
  apply (normalGL v U).parallel (x := liftInt v ∘ x i) (normalize v hn) (a := d) _ surv
  have rep : inc v ∘ (liftInt v ∘ x i) = x i := funext fun j => coe_liftInt v (clean.integral hi j)
  rwa [rep]

/-- A single target hyperplane detects the discrepancy, with opposite
all/few counts on two (possibly different) templates at a good prime. -/
theorem opposite_lists [NumberField K] [NeZero m] (C : Catalogue τ I K m) (broad : C.Broad b)
    {t u : τ} (ht : t ∈ C.menu) (hu : u ∈ C.menu) {p : HeightOneSpectrum (𝓞 K)} (hp : p ∉ C.exceptions)
    (M N : (Mat m K)ˣ) (hm : ¬ Match (p.valuation K) (M : Mat m K)) (hn : Match (p.valuation K) (N : Mat m K))
    (y z : I → Vec m K)
    (hy : ∀ i ∈ C.slots t, y i ≠ 0 ∧ ∃ d : K, y i = d • (M : Mat m K).mulVec (C.col t i))
    (hz : ∀ i ∈ C.slots u, z i ≠ 0 ∧ ∃ d : K, z i = d • (N : Mat m K).mulVec (C.col u i)) :
    ∃ f : Vec m (F (p.valuation K)) →ₗ[F (p.valuation K)] F (p.valuation K), f ≠ 0 ∧
      ((C.slots t).filter fun i => project (p.valuation K) (y i) ∉ f.ker).card ≤ b ∧
      ((C.slots u).filter fun i => project (p.valuation K) (z i) ∈ f.ker).card ≤ b := by
  let v := p.valuation K
  obtain ⟨f,hf,h₁,h₂⟩ := Residue.exists_opposite_hyperplane (normalGL v M).T (normalGL v N).T
    (fun h => hm ((normalGL v M).match_of_surj h)) ((match_iff_surjective _).mp hn)
  dsimp only [v] at h₁ h₂
  refine ⟨f,hf,?_,?_⟩
  · simpa only [h₁,ne_eq,decide_eq_true_eq] using list_test M _ _ y (C.clean_off hp ht) (broad _ ht) hy f.ker
  · simpa only [h₂,ne_eq,Bool.not_eq_false,decide_eq_true_eq] using list_test N _ _ z (C.clean_off hp hu) (broad _ hu) hz f.ker

end
end E101.Weld.Arithmetic
