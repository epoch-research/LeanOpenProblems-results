import Submission.Proof.ConeDep17
import Submission.Proof.QuadJet17

/-! .                                                                            -/

namespace Erdos1083.HomogJet17
noncomputable section
open Module Submodule MvPolynomial FlatDivisor ConeDep17
variable {σ K : Type*} [Field K]

/-- .                                                        -/
def homog (f : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ i ∈ Finset.range (f.totalDegree+1), rename some (homogeneousComponent i f) * X none ^ (f.totalDegree-i)

theorem homog_isHomogeneous (f : MvPolynomial σ K) : (homog f).IsHomogeneous f.totalDegree := by
  unfold homog
  apply IsHomogeneous.sum
  intro i hi
  have h : i ≤ f.totalDegree := by simpa using hi
  have h' := (homogeneousComponent_isHomogeneous i f).rename_isHomogeneous (f := some)
  simpa [Nat.add_sub_of_le h] using h'.mul (isHomogeneous_X_pow none (f.totalDegree-i))

@[simp] theorem eval_homog_gradeOne (f : MvPolynomial σ K) (x : σ → K) :
    eval (gradeOne x) (homog f) = eval x f := by
  have he : gradeOne x ∘ some = x := rfl
  simpa only [he, homog, map_sum, map_mul, map_pow, eval_X, eval_rename, gradeOne, Option.elim_none,
    one_pow, mul_one] using congrArg (eval x) f.sum_homogeneousComponent

/-- .                                           -/
def vel : (σ → K) →ₗ[K] (Option σ → K) where
  toFun v := fun i ↦ i.elim 0 v
  map_add' x y := by funext i; cases i <;> simp
  map_smul' r x := by funext i; cases i <;> simp

@[simp] theorem vel_none (x : σ → K) : vel x none = 0 := rfl
@[simp] theorem vel_some (x : σ → K) (i : σ) : vel x (some i) = x i := rfl

section Tangent
variable [Fintype σ] [Infinite K]

/-- .                                                                                           -/
theorem grad_homog_vel (f : MvPolynomial σ K) (x v : σ → K) :
    grad (homog f) (gradeOne x) (vel v) = grad f x v := by
  have h : along (gradeOne x) (vel v) (homog f) = along x v f := Polynomial.funext fun t ↦ by
    have ht : gradeOne x + t • vel v = gradeOne (x+t•v) := by
      funext i; cases i <;> simp [gradeOne]
    rw [eval_along, eval_along, ht, eval_homog_gradeOne]
  rw [← derivative_along, h, derivative_along]

/-- .                                                                                
                                                      -/
theorem tangent_cone_le (S : Set (MvPolynomial σ K)) (A : Set (MvPolynomial (Option σ) K))
    (ha : homog '' S ⊆ A) (x : σ → K) :
    finrank K (tangent A (gradeOne x)) ≤ finrank K (tangent S x) + 1 := by
  let T := tangent A (gradeOne x)
  let Q : (Option σ → K) →ₗ[K] (σ → K) := LinearMap.funLeft K K some
  let l : Dual K (Option σ → K) := LinearMap.proj none
  let J := T ⊓ l.ker
  have hsame (v : J) : vel (Q v.val) = v.val := by
    funext i; cases i with
    | none => exact v.property.2.symm
    | some i => rfl
  have hinj : Function.Injective (Q.domRestrict J) := fun i j h ↦ Subtype.ext <|
    (hsame i).symm.trans ((congrArg vel h).trans (hsame j))
  have hsub : (Q.domRestrict J).range ≤ tangent S x := by
    rintro _ ⟨v,rfl⟩
    apply (Submodule.mem_iInf _).mpr
    intro ⟨f,hf⟩
    change grad f x (Q v.val) = 0
    rw [← grad_homog_vel, hsame]
    exact (Submodule.mem_iInf _).mp v.property.1 ⟨homog f, ha ⟨_, hf, rfl⟩⟩
  have hJ := (LinearMap.finrank_range_of_inj hinj).symm.le.trans (Submodule.finrank_mono hsub)
  exact (QuadJet17.finrank_inf_ker_add_one T l).trans (Nat.add_le_add_right hJ 1)

end Tangent
end
end Erdos1083.HomogJet17
