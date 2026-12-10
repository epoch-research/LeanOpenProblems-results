import Submission.Lower.FiberCertificate
import Submission.Lower.Pivot

/-! The full-rank linear incidence elimination used for each finite overlap/placement pattern.
    `V` indexes both placement coordinates and any shared level coordinates, `L` the coefficient
    blocks, `M` the columns (monomials), `h` the distinct edge points. -/
namespace BCResearch
open MvPolynomial Matrix Function
open scoped Matrix
noncomputable section

private theorem split_relation {K V M L J : Type} [Field K] [Fintype V] [Fintype M]
    [Fintype L] [Fintype J] {s h : ℕ} (e : Fin h ⊕ J ≃ M)
    (B : Matrix (Fin h) M (MvPolynomial V K)) (W : L → Fin h → MvPolynomial V K)
    (Z : Fin s → MvPolynomial V K) (dim : Fintype.card V+1 < Fintype.card L*h+s) :
    ∃ Q : MvPolynomial (Fin s ⊕ (L × M)) K, Q ≠ 0 ∧
      ∀ (E : Type) [Field E] [Algebra K E] (v : V → E) (c : L × M → E),
        ((B.map (aeval v)).submatrix id (fun i ↦ e (.inl i))).det ≠ 0 →
        (∀ l, B.map (aeval v) *ᵥ (fun m ↦ c (l,m)) = fun i ↦ aeval v (W l i)) →
        aeval (Sum.elim (fun j ↦ aeval v (Z j)) c) Q = 0 := by
  classical
  let S := V ⊕ (L × J)
  let lift : MvPolynomial V K →ₐ[K] MvPolynomial S K := rename Sum.inl
  let U : Matrix (Fin h) (Fin h) (MvPolynomial S K) := fun i j ↦ lift (B i (e (.inl j)))
  let rhs (l : L) (i : Fin h) : MvPolynomial S K := lift (W l i) -
    ∑ j : J, lift (B i (e (.inr j))) * X (Sum.inr (l,j))
  let F : Fin s ⊕ (L × M) → MvPolynomial (Option S) K := Sum.elim
    (fun j ↦ rename some (lift (Z j)))
    (fun (lc : L × M) ↦ (e.symm lc.2).elim (pivotPoly U (rhs lc.1))
      (fun j ↦ X (some (Sum.inr (lc.1,j)))))
  have hdim : Fintype.card (Option S) < Fintype.card (Fin s ⊕ (L × M)) := by
    have he := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at he
    simp only [S, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      ← he, Nat.mul_add]
    omega
  obtain ⟨Q, hQ, hQ'⟩ := polynomial_relation hdim F
  refine ⟨Q, hQ, ?_⟩
  intro E _ _ v c hd hc
  let x : S → E := Sum.elim v (fun lj : L × J ↦ c (lj.1, e (.inr lj.2)))
  have hlift (p : MvPolynomial V K) : aeval x (lift p) = aeval v p := aeval_rename ..
  have hmat : (aeval x).mapMatrix U = (B.map (aeval v)).submatrix id (fun i ↦ e (.inl i)) := by
    ext i j; exact hlift _
  have hu (l : L) : (aeval x).mapMatrix U *ᵥ (fun j ↦ c (l,e (.inl j))) =
      fun i ↦ aeval x (rhs l i) := by
    ext i
    have h := congrFun (hc l) i
    change (∑ m, aeval v (B i m) * c (l,m)) = aeval v (W l i) at h
    rw [← e.sum_comp (fun m ↦ aeval v (B i m) * c (l,m)), Fintype.sum_sum_type] at h
    rw [hmat]; change _ = aeval x (lift (W l i) - _)
    simp only [map_sub, map_sum, map_mul, aeval_X, hlift, eq_sub_iff_add_eq]
    exact h
  let t := ((aeval x).mapMatrix U).det⁻¹
  let inp : Option S → E := Option.elim' t x
  have hout : Sum.elim (fun j ↦ aeval v (Z j)) c = fun j ↦ aeval inp (F j) := by
    funext j
    rcases j with j | ⟨l,m⟩
    · change _ = aeval inp (rename some (lift (Z j)))
      rw [aeval_rename]; exact (hlift _).symm
    · obtain ⟨k, rfl⟩ := e.surjective m
      cases k with
      | inl j =>
        simp only [F, Sum.elim_inr, Equiv.symm_apply_apply, Sum.elim_inl]
        exact (pivotPoly_recovers U (rhs l) x _ (hu l) (hmat.symm ▸ hd) j).symm
      | inr j => simp [F, inp, x]
  rw [hout, ← aeval_bind₁, bind₁, hQ', map_zero]

/-- One formal eliminant for *all* full-rank incidences of a fixed pattern, in every field
    extension. The pivot is not fixed in advance. -/
theorem full_rank_relation {K V M L : Type} [Field K] [Fintype V] [Fintype M] [Fintype L]
    {s h : ℕ} (B : Matrix (Fin h) M (MvPolynomial V K)) (W : L → Fin h → MvPolynomial V K)
    (Z : Fin s → MvPolynomial V K) (dim : Fintype.card V+1 < Fintype.card L*h+s) :
    ∃ Q : MvPolynomial (Fin s ⊕ (L × M)) K, Q ≠ 0 ∧
      ∀ (E : Type) [Field E] [Algebra K E] (v : V → E) (c : L × M → E),
        Surjective (B.map (aeval v)).mulVec →
        (∀ l, B.map (aeval v) *ᵥ (fun m ↦ c (l,m)) = fun i ↦ aeval v (W l i)) →
        aeval (Sum.elim (fun j ↦ aeval v (Z j)) c) Q = 0 := by
  classical
  let J (f : Fin h ↪ M) := {m : M // m ∉ Set.range f}
  let e (f : Fin h ↪ M) : Fin h ⊕ J f ≃ M :=
    ((Equiv.ofInjective f f.injective).sumCongr (.refl _)).trans (Equiv.sumCompl _)
  choose q hq hq' using fun (f : Fin h ↪ M) ↦ split_relation (e f) B W Z dim
  refine ⟨∏ f, q f, Finset.prod_ne_zero_iff.mpr (fun f _ ↦ hq f), ?_⟩
  intro E _ _ v c hr hc
  obtain ⟨f, hf⟩ := pivot_columns _ hr
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ f) (hq' f E v c hf hc)

#print axioms full_rank_relation
end
end BCResearch
