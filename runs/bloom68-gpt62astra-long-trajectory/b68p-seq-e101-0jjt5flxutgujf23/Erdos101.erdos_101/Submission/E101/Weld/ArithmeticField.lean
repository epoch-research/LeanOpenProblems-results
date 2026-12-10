import Submission.E101.Weld.ArithmeticTests

/-! # Change of field in the marked linear calculations

In addition to the source-slot cap, the field-form cover can be taken by
actual ambient hyperplanes. Conversely a relation between scalar-extended
independent inputs and a rational output descends with its coefficients.
This last fact is for *one* measured marked row; no rational linear section
of the forward measurement is used to replace the original rays. -/
namespace E101.Weld.Arithmetic
open Matrix Finset Local Function SubfieldTest Module
open scoped Classical
noncomputable section
variable {K L : Type*} [Field K] [Field L] (φ : K →+* L) {m n : ℕ}

private def extendCovector (f : Vec m K →ₗ[K] K) : Vec m L →ₗ[L] L :=
  (Pi.basisFun L (Fin m)).constr L fun j => φ (f ((Pi.basisFun K (Fin m)) j))

private theorem extend_on (f : Vec m K →ₗ[K] K) (x : Vec m K) : extendCovector φ f (φ ∘ x) = φ (f x) := by
  let b := Pi.basisFun K (Fin m)
  let B := Pi.basisFun L (Fin m)
  have e : ∑ i, φ (x i) • B i = φ ∘ x := by simpa only [B,Pi.basisFun_repr,Function.comp_apply] using B.sum_repr (φ ∘ x)
  have e' : ∑ i, x i • b i = x := by simpa only [b,Pi.basisFun_repr] using b.sum_repr x
  rw [← e]; conv_rhs => rw [← e']; simp only [map_sum,map_smul,smul_eq_mul,map_mul]
  simp only [extendCovector,B,b,map_sum,map_smul,Basis.constr_basis,smul_eq_mul]

/-- This is a statement about the full ambient cones, not just one finite
list of literal coordinates. Hyperplanes are pulled back to the source
frame; applying its placement gives the invariant version. -/
theorem ambient_cover [NeZero m] (M : (Mat m L)ˣ) : Descends φ (M : Mat m L) ∨
    ∃ f : Fin m → Vec m L →ₗ[L] L, (∀ j, f j ≠ 0) ∧ ∀ q, Rational φ q →
      Rational φ ((M : Mat m L).mulVec q) → ∃ j, f j q = 0 := by
  rcases all_or_cover φ M with same | ⟨f,hf,cover⟩
  · exact Or.inl same
  · refine Or.inr ⟨fun j => extendCovector φ (f j),?_,?_⟩
    · intro j he; change extendCovector φ (f j) = 0 at he; apply hf j; apply LinearMap.ext; intro x; apply φ.injective
      change φ (f j x) = φ 0; rw [← extend_on φ,he]; simp
    · rintro _ ⟨c,hc,x,rfl⟩ h
      rw [mulVec_smul,rational_smul φ hc] at h
      obtain ⟨j,hj⟩ := cover x h
      exact ⟨j,by rw [map_smul,extend_on,hj,map_zero,smul_zero]⟩

private theorem map_comb (x : Fin n → Vec m K) (a : Fin n → K) :
    φ ∘ (∑ j, a j • x j) = ∑ j, φ (a j) • (φ ∘ x j) := by
  funext i; simp [Finset.sum_apply,Function.comp_apply]

/-- A `K`-linear retraction of the *scalar* embedding first gives some
`K`-coefficients; independence then identifies the given ambient ones. -/
theorem descend_combination {x : Fin n → Vec m K} {y : Vec m K} {c : Fin n → Lˣ}
    (ind : LinearIndependent L (fun i => φ ∘ x i))
    (eqn : φ ∘ y = ∑ i, (c i : L) • (φ ∘ x i)) :
    LinearIndependent K x ∧ ∃ a : Fin n → Kˣ, (∀ i, φ (a i : K) = (c i : L)) ∧ y = ∑ i, (a i : K) • x i := by
  let := φ.toAlgebra
  let f := Algebra.linearMap K L
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr φ.injective)
  have fix (a : K) : g (φ a) = a := LinearMap.congr_fun hg a
  let A (i) := g (c i : L)
  have rel : y = ∑ i, A i • x i := by
    funext k; have e := congrArg g (congrFun eqn k)
    change g (φ (y k)) = _ at e; rw [fix,Finset.sum_apply,map_sum] at e
    rw [Finset.sum_apply]; refine e.trans (sum_congr rfl ?_); intro i _
    change g ((c i : L) * φ (x i k)) = A i * x i k
    rw [mul_comm,← show (x i k) • (c i : L) = φ (x i k) * (c i : L) from Algebra.smul_def ..,map_smul]; exact mul_comm ..
  have compat := ind.fintypeLinearCombination_injective (show Fintype.linearCombination L (fun i => φ ∘ x i) (φ ∘ A) =
    Fintype.linearCombination L (fun i => φ ∘ x i) (fun i => (c i : L)) from ((map_comb φ x A).symm.trans ((congrArg (φ ∘ ·) rel.symm).trans eqn)))
  have eqc (i) : φ (A i) = (c i : L) := congrFun compat i
  refine ⟨Fintype.linearIndependent_iff.mpr (fun a h i => φ.injective ?_),fun i => Units.mk0 (A i) (fun e => (c i).ne_zero (by rw [← eqc,e,map_zero])),eqc,rel⟩
  have hz : ∑ j, φ (a j) • (φ ∘ x j) = 0 := by rw [← map_comb,h]; funext l; exact map_zero φ
  exact (Fintype.linearIndependent_iff.mp ind (φ ∘ a) hz i).trans (map_zero φ).symm

end
end E101.Weld.Arithmetic
