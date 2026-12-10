import Submission.PolyGerm

/-! A polynomial family with a recoverable Vandermonde block on any `m` distinct inputs.
The directions are fixed in advance, independently of the extension field and of the inputs. -/
namespace TurEx.Poly
noncomputable section
open MvPolynomial

def project {K : Type} [Field K] {n : ℕ} (d : K) (x : Fin n → K) : K :=
  ∑ j, x j * d ^ (j : ℕ)

private lemma separating_direction {K D E : Type} [Field K] [Fintype D] [Fintype E]
    {n : ℕ} (d : D ↪ K) (x : E ↪ (Fin n → K))
    (large : Fintype.card E * Fintype.card E * n < Fintype.card D) :
    ∃ j : D, Function.Injective (fun e ↦ project (d j) (x e)) := by
  classical
  let bad (p : E × E) := Finset.univ.filter fun j : D ↦
    p.1 ≠ p.2 ∧ project (d j) (x p.1) = project (d j) (x p.2)
  have bound (p : E × E) : (bad p).card ≤ n := by
    by_contra! hn
    obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := ↥(bad p))
      (by simpa using hn.le)
    have hz := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
      (f := fun j ↦ d (h j)) (v := fun j ↦ x p.1 j - x p.2 j)
      (d.injective.comp (Subtype.val_injective.comp h.injective)) (fun j ↦ by
        simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
        exact (Finset.mem_filter.mp (h j).2).2.2)
    have hx : p.1 = p.2 := x.injective (funext fun j ↦ sub_eq_zero.mp (congrFun hz j))
    have hemp : bad p = ∅ := by ext j; simp [bad, hx]
    simp [hemp] at hn
  let B := Finset.univ.biUnion bad
  have hcard : B.card ≤ Fintype.card E * Fintype.card E * n := calc
    B.card ≤ ∑ p : E × E, (bad p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : E × E, n := Finset.sum_le_sum fun p _ ↦ bound p
    _ = _ := by simp
  have ht : B ≠ Finset.univ := fun he ↦ (large.not_ge <| by simpa [he] using hcard)
  obtain ⟨j,hj⟩ : ∃ j, j ∉ B := by simpa [Finset.eq_univ_iff_forall] using ht
  refine ⟨j, fun e f he ↦ ?_⟩
  by_contra hef
  exact hj (Finset.mem_biUnion.mpr ⟨(e,f), Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hef, he⟩⟩)

abbrev Dim (b a : ℕ) := Fintype.card (XY b a)
abbrev Dir (b a m : ℕ) := Fin (m*m*Dim b a+1)
abbrev Coeff (b a m : ℕ) := Dir b a m × (Fin a × Fin m)

def axis (b a : ℕ) : Fin (Dim b a) ≃ XY b a := (Fintype.equivFin _).symm

def slope {b a m : ℕ} (d : Dir b a m) : Over2 := Infinite.natEmbedding Over2 d.val

def family (b a m : ℕ) : Family (Coeff b a m) b a := fun i ↦
  ∑ d : Dir b a m, ∑ k : Fin m,
    X (.inl (d,i,k)) * (∑ j : Fin (Dim b a), X (.inr (axis b a j)) * C (slope d ^ (j : ℕ))) ^ (k : ℕ)

lemma family_eval {K : Type} [Field K] [Algebra Over2 K] {b a m : ℕ}
    (c : Coeff b a m → K) (x : XY b a → K) (i : Fin a) :
    eval x (specialize (family b a m) c i) = ∑ d : Dir b a m, ∑ k : Fin m,
      c (d,i,k) * project (algebraMap Over2 K (slope d)) (x ∘ axis b a) ^ (k : ℕ) := by
  rw [eval_specialize]; simp [family, project]

lemma family_separates {K : Type} [Field K] [Algebra Over2 K] {b a m : ℕ}
    (x : Fin m ↪ (XY b a → K)) :
    ∃ d : Dir b a m, Function.Injective
      (fun i ↦ project (algebraMap Over2 K (slope d)) (x i ∘ axis b a)) := by
  let dir : Dir b a m ↪ K := ⟨fun d ↦ algebraMap Over2 K (slope d),
    (algebraMap Over2 K).injective.comp ((Infinite.natEmbedding Over2).injective.comp Fin.val_injective)⟩
  let vec : Fin m ↪ (Fin (Dim b a) → K) := ⟨fun i ↦ x i ∘ axis b a,
    fun i j h ↦ x.injective (funext fun t ↦ by simpa using congrFun h ((axis b a).symm t))⟩
  exact separating_direction dir vec (by simp [Dir])

/-- Over an intermediate field containing all nodes and values of a square interpolation
problem, the unknown coefficients also belong to the intermediate field. -/
lemma recover {K : Type} [Field K] [Algebra Over2 K] (B : IntermediateField Over2 K)
    {m : ℕ} (z c : Fin m → K) (hz : Function.Injective z) (hzB : ∀ i, z i ∈ B)
    (hval : ∀ i, ∑ k, c k * z i ^ (k : ℕ) ∈ B) : ∀ k, c k ∈ B := by
  classical
  let Z (i) : B := ⟨z i, hzB i⟩
  let Y (i) : B := ⟨_, hval i⟩
  have hi : Function.Injective Z := fun i j hij ↦ hz (congrArg Subtype.val hij)
  have hs : Function.Surjective (Matrix.vandermonde Z).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr <| (Matrix.isUnit_iff_isUnit_det _).mpr <|
      isUnit_iff_ne_zero.mpr <| Matrix.det_vandermonde_ne_zero_iff.mpr hi
  obtain ⟨v,hv⟩ := hs Y
  have eqs (i : Fin m) : ∑ k, (v k : K) * z i ^ (k : ℕ) = ∑ k, c k * z i ^ (k : ℕ) := by
    have hh := congrArg Subtype.val (congrFun hv i)
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Z, Y, mul_comm] using hh
  have heq := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := fun k ↦ (v k : K) - c k)
    hz (fun i ↦ by simpa only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using eqs i)
  intro k
  rw [← sub_eq_zero.mp (congrFun heq k)]; exact (v k).2
end
end TurEx.Poly
