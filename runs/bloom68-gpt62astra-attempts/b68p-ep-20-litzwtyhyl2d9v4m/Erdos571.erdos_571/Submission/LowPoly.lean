import Submission.Pattern

/-! Polynomial separation, elimination and finite-grid tools for the lower bound. -/

namespace E571.Low
noncomputable section
open MvPolynomial Finset Function

/-- More outputs than parameters give a polynomial relation, before any specialization. -/
theorem poly_relation {K V W : Type} [Field K] [Fintype V] [Fintype W]
    (h : Fintype.card V < Fintype.card W) (y : W → MvPolynomial V K) :
    ∃ R : MvPolynomial W K, R ≠ 0 ∧ aeval y R = 0 := by
  by_contra! hc
  have hi : AlgebraicIndependent K y := algebraicIndependent_iff.mpr fun p hp ↦
    of_not_not fun hn ↦ hc p hn hp
  have hl := hi.cardinalMk_le_trdeg
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
    Nat.cast_le] at hl
  omega

/-- Grid nonvanishing, in a form convenient for box arguments. -/
theorem grid {F I : Type} [Field F] [Finite I] (P : MvPolynomial I F)
    (hn : P ≠ 0) (s : I → Finset F) (hs : ∀ i, P.totalDegree < (s i).card) :
    ∃ x : I → F, (∀ i, x i ∈ s i) ∧ eval x P ≠ 0 := by
  by_contra! h
  exact hn (eq_zero_of_eval_zero_at_prod_finset P s
    (fun i ↦ (degreeOf_le_totalDegree P i).trans_lt (hs i)) h)

/-- The projection with a direction from the fixed base field. -/
def proj {K I R : Type} [Field K] [Fintype I] [CommRing R] [Algebra K R]
    (g : I → K) (x : I → R) : R := ∑ i, algebraMap K R (g i) * x i

@[simp] theorem map_proj {K I R S : Type} [Field K] [Fintype I] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (g : I → K) (x : I → R) :
    f (proj g x) = proj g (fun i ↦ f (x i)) := by simp [proj]

/-- At most `m*m` hyperplanes are excluded in choosing a separating direction.
The assertion holds for points over *any* extension of the fixed field. -/
theorem separating_direction {K I F : Type} [Field K] [Fintype K] [Fintype I]
    [Field F] [Algebra K F] {m : ℕ} (hK : m*m < Fintype.card K)
    (x : Fin m → I → F) (hx : Injective x) :
    ∃ g : I → K, Injective fun i ↦ proj g (x i) := by
  classical
  let L (i : Fin m) : MvPolynomial I F := ∑ d, X d * C (x i d)
  have hL (i : Fin m) : (L i).totalDegree ≤ 1 := totalDegree_finsetSum_le fun d _ ↦
    (totalDegree_mul _ _).trans (by simp)
  have hI : Injective L := by
    intro i j hij
    apply hx
    funext d
    have e := congrArg (MvPolynomial.eval (fun k ↦ if k = d then (1 : F) else 0)) hij
    simpa [L, ite_mul] using e
  let B (ij : Fin m × Fin m) : MvPolynomial I F :=
    if ij.1 = ij.2 then 1 else L ij.1 - L ij.2
  have hB (ij) : B ij ≠ 0 := by
    by_cases h : ij.1 = ij.2 <;> simp [B, h, sub_eq_zero, hI.eq_iff]
  have hdB (ij) : (B ij).totalDegree ≤ 1 := by
    dsimp [B]; split <;> first | simp | exact (totalDegree_sub ..).trans (max_le (hL _) (hL _))
  let P := ∏ ij, B ij
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ij _ ↦ hB ij
  have hdP : P.totalDegree ≤ m*m := calc
    _ ≤ ∑ ij, (B ij).totalDegree := totalDegree_finsetProd ..
    _ ≤ ∑ _ : Fin m × Fin m, 1 := sum_le_sum fun ij _ ↦ hdB ij
    _ = _ := by simp
  let e : K ↪ F := ⟨algebraMap K F, (algebraMap K F).injective⟩
  obtain ⟨z, hz, hne⟩ := grid P hP (fun _ ↦ univ.map e) (fun _ ↦ by simpa using hdP.trans_lt hK)
  have hz' (i : I) : ∃ k : K, algebraMap K F k = z i := by simpa [e] using hz i
  choose g hg using hz'
  refine ⟨g, fun {i j} heq ↦ ?_⟩
  by_contra hn
  apply hne
  simp only [P, map_prod, Finset.prod_eq_zero_iff]
  refine ⟨(i,j), mem_univ _, ?_⟩
  simpa [B, hn, L, ← hg, proj] using sub_eq_zero.mpr heq

/-- Uniform bound for partially evaluating coefficients, with no assumptions on field size. -/
private theorem partial_bound {K T U : Type} [Field K] (p : MvPolynomial (T ⊕ U) K) :
    ∃ D : ℕ, ∀ (F : Type) [Field F] [Algebra K F] (c : U → F),
      (aeval (Sum.elim X (C ∘ c) : T ⊕ U → MvPolynomial T F) p).totalDegree ≤ D := by
  induction p using MvPolynomial.induction_on with
  | C k => exact ⟨0, fun F _ _ c ↦ by simp [MvPolynomial.algebraMap_apply]⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp; obtain ⟨Q,hQ⟩ := hq
    refine ⟨max P Q, fun F _ _ c ↦ ?_⟩
    rw [map_add]
    exact (totalDegree_add ..).trans (max_le_max (hP F c) (hQ F c))
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    refine ⟨P+1, fun F _ _ c ↦ ?_⟩
    rw [map_mul, aeval_X]
    exact (totalDegree_mul ..).trans (Nat.add_le_add (hP F c) (by cases i <;> simp))

/-- A nonzero polynomial admits a choice of coefficients whose fiber cannot vanish
on any sufficiently large box. The bounds and polynomial are independent of the extension. -/
theorem specialize_grid {K T U : Type} [Field K] [Finite T] [Finite U]
    (R : MvPolynomial (T ⊕ U) K) (hn : R ≠ 0) :
    ∃ D : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F],
      R.totalDegree < Fintype.card F → ∃ c : U → F, ∀ s : T → Finset F,
      (∀ i, D < (s i).card) → ∃ w : T → F, (∀ i, w i ∈ s i) ∧ aeval (Sum.elim w c) R ≠ 0 := by
  classical
  obtain ⟨D,hD⟩ := partial_bound R
  refine ⟨D, fun F _ _ _ hq ↦ ?_⟩
  let R' := map (algebraMap K F) R
  have hi := (algebraMap K F).injective
  have hn' : R' ≠ 0 := by
    intro h
    apply hn
    exact map_injective _ hi (h.trans (map_zero _).symm)
  have hd' : R'.totalDegree = R.totalDegree := by
    simp [R', totalDegree, support_map_of_injective R hi]
  obtain ⟨z, _, hz⟩ := grid R' hn' (fun _ ↦ univ) (fun _ ↦ by simpa [hd'] using hq)
  let c := z ∘ Sum.inr
  let p := aeval (Sum.elim X (C ∘ c) : T ⊕ U → MvPolynomial T F) R
  have ev (w : T → F) : eval w p = aeval (Sum.elim w c) R := by
    simpa [p, Algebra.algebraMap_self] using (aeval_sumElim R c w).symm
  have hp : p ≠ 0 := by
    intro h
    apply hz
    have he : Sum.elim (z ∘ Sum.inl) c = z := by funext i; cases i <;> rfl
    have h0 := (ev (z ∘ Sum.inl)).symm.trans (show eval _ p = 0 by rw [h, map_zero])
    rw [he] at h0
    exact (eval₂_eq_eval_map ..).symm.trans h0
  refine ⟨c, fun s hs ↦ ?_⟩
  obtain ⟨w,hw,hnw⟩ := grid p hp s (fun i ↦ (hD F c).trans_lt (hs i))
  exact ⟨w,hw, by rwa [← ev]⟩

end
end E571.Low
