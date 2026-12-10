import Submission.PolyHost

/-! # Avoiding a seed power from a polynomial relation

Fix the coefficient part of a nonvanishing assignment for the relation. In a
sufficiently large power, some coordinate of the distinguished nonroot takes
many values. On those values the specialized polynomial has an injective
nonvanishing assignment, selecting copies on which the relation cannot hold.
-/

namespace E571.Lower

open MvPolynomial

section Specialization

variable {A Z K : Type} [Field K] [Algebra (ZMod 2) K]

/-- Substitute the host coefficients, leaving the observation variables free. -/
private noncomputable def specialize (c : A → K) :
    MvPolynomial (A ⊕ Z) (ZMod 2) →+* MvPolynomial Z K :=
  eval₂Hom (C.comp (algebraMap (ZMod 2) K)) (Sum.elim (C ∘ c) X)

private theorem eval_specialize (c : A → K) (z : Z → K)
    (R : MvPolynomial (A ⊕ Z) (ZMod 2)) :
    eval z (specialize c R) = aeval (Sum.elim c z) R := by
  rw [specialize, map_eval₂Hom, aeval_eq_eval₂Hom]
  refine eval₂Hom_congr ?_ ?_ rfl
  · apply RingHom.ext
    intro a
    simp
  · funext s
    cases s <;> simp

private theorem specialize_degree (c : A → K) (R : MvPolynomial (A ⊕ Z) (ZMod 2)) :
    (specialize c R).totalDegree ≤ R.totalDegree := by
  classical
  let g : A ⊕ Z → MvPolynomial Z K := Sum.elim (C ∘ c) X
  have hg (s : A ⊕ Z) : (g s).totalDegree ≤ 1 := by cases s <;> simp [g]
  calc
    (specialize c R).totalDegree =
        (∑ d ∈ R.support, specialize c (monomial d (R.coeff d))).totalDegree := by
      rw [← map_sum, support_sum_monomial_coeff]
    _ ≤ R.totalDegree := by
      apply totalDegree_finsetSum_le
      intro d hd
      rw [specialize, eval₂Hom_monomial]
      change (C (algebraMap (ZMod 2) K (R.coeff d)) * ∏ s ∈ d.support, g s ^ d s).totalDegree ≤ _
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      calc
        _ ≤ ∑ s ∈ d.support, (g s ^ d s).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ s ∈ d.support, d s := Finset.sum_le_sum fun s _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d s) (hg s))
        _ ≤ R.totalDegree := le_totalDegree hd

private theorem exists_good_coeff [Fintype K] (R : MvPolynomial (A ⊕ Z) (ZMod 2))
    (hR : R ≠ 0) (hK : R.totalDegree < Fintype.card K) :
    ∃ c : A → K, specialize c R ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_zmod2_aeval_ne_zero R hR hK
  refine ⟨w ∘ Sum.inl, ?_⟩
  intro hzero
  have he := eval_specialize (w ∘ Sum.inl) (w ∘ Sum.inr) R
  have hsplit : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext s; cases s <;> rfl
  rw [hzero, map_zero, hsplit] at he
  exact hw he.symm

end Specialization

/-- Count the flag as well as the coordinate values. In a large coordinate
image, distinct nonvanishing observations lift to distinct copy indices. -/
private theorem select_copies {K : Type} [Field K] {b t T n : ℕ}
    (Q : MvPolynomial (Fin t) K) (hQ : Q ≠ 0) (hdeg : Q.totalDegree + (t - 1) ≤ n)
    (v : Fin T → Bool × (Fin b → K)) (hv : Function.Injective v) (hT : 2 * n ^ b < T) :
    ∃ (i : Fin b) (js : Fin t ↪ Fin T), eval (fun j => (v (js j)).2 i) Q ≠ 0 := by
  classical
  let vals (i : Fin b) := Finset.univ.image (fun j : Fin T => (v j).2 i)
  have mem (j : Fin T) (i : Fin b) : (v j).2 i ∈ vals i :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨i, hi⟩ : ∃ i, n < (vals i).card := by
    by_contra! h
    let enc (j : Fin T) : Bool × ((i : Fin b) → vals i) :=
      ((v j).1, fun i => ⟨_, mem j i⟩)
    have henc : Function.Injective enc := by
      intro j k he
      exact hv (congrArg (fun p : Bool × ((i : Fin b) → vals i) =>
        (p.1, fun i => (p.2 i).val)) he)
    have hcard : T ≤ 2 * ∏ i, (vals i).card := by
      simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
        Fintype.card_coe] using Fintype.card_le_of_injective enc henc
    have hprod : ∏ i, (vals i).card ≤ ∏ _ : Fin b, n := Finset.prod_le_prod' fun i _ => h i
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    exact hT.not_ge (hcard.trans (Nat.mul_le_mul_left 2 hprod))
  have hgrid : Q.totalDegree + (Fintype.card (Fin t) - 1) < (vals i).card := by
    simpa only [Fintype.card_fin] using hdeg.trans_lt hi
  obtain ⟨x, hx, hinj, hn⟩ := exists_injective_eval_ne_zero Q hQ (vals i) hgrid
  have pre (j : Fin t) : ∃ k : Fin T, (v k).2 i = x j := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hx j)
    exact ⟨k, hk⟩
  choose js hjs using pre
  have hjs' : Function.Injective js := by
    intro j k he
    apply hinj
    rw [← hjs j, ← hjs k, he]
  refine ⟨i, ⟨js, hjs'⟩, ?_⟩
  change eval (fun j => (v (js j)).2 i) Q ≠ 0
  simpa only [hjs] using hn

private theorem graph_adj_edge (H : Diagram) (e : H.E) : H.graph.Adj (H.l e) (H.r e) := by
  refine ⟨?_, Or.inl ⟨e, rfl, rfl⟩⟩
  intro he
  have hs := congrArg H.side he
  simp only [H.side_l, H.side_r, Bool.false_eq_true] at hs

/-- Keep the shared roots fixed and reindex only the private vertices. -/
private def selectVertices (P : Seed) {t T : ℕ} (js : Fin t ↪ Fin T) :
    (P.power t).V ↪ (P.power T).V :=
  (Function.Embedding.refl P.R).sumMap (js.prodMap (Function.Embedding.refl P.I))

private theorem selectVertices_loc (P : Seed) {t T : ℕ} (js : Fin t ↪ Fin T)
    (j : Fin t) (v : P.R ⊕ P.I) : selectVertices P js (P.loc j v) = P.loc (js j) v := by
  cases v <;> rfl

private theorem fits_select (P : Seed) (h : SizeOK P) {K : Type} [Field K] {m t T : ℕ}
    {c : Coeff P m → K} {f : (P.power T).V ↪ Node P K} (hf : Fits P h m T c f)
    (js : Fin t ↪ Fin T) : Fits P h m t c ((selectVertices P js).trans f) := by
  rintro ⟨j, e⟩
  change (host P h m c).Adj (f (selectVertices P js (P.loc j (P.l e))))
    (f (selectVertices P js (P.loc j (P.r e))))
  rw [selectVertices_loc, selectVertices_loc]
  exact hf (js j, e)

/-- A nonzero relation on fitting placements of the small power gives a
uniform power avoided by a polynomial host over every sufficiently large field. -/
theorem avoid_of_relation (P : Seed) (h : SizeOK P) (i₀ : P.I)
    (R : MvPolynomial (Coeff P (degBox P) ⊕ Fin (small P)) (ZMod 2))
    (hR : R ≠ 0) (works : RelationFor P h i₀ R) :
    ∃ T B : ℕ, 0 < T ∧ ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      B < Fintype.card K → ∃ c : Coeff P (degBox P) → K,
        ((P.power T).graph).Free (host P h (degBox P) c) := by
  let n := R.totalDegree + small P + 1
  let T := 2 * n ^ Fintype.card P.E + 1
  refine ⟨T, R.totalDegree, Nat.zero_lt_succ _, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c, hc⟩ := exists_good_coeff R hR hK
  refine ⟨c, ?_⟩
  rintro ⟨copy⟩
  let f := copy.toEmbedding
  have hf : Fits P h (degBox P) T c f :=
    fun e => copy.toHom.map_adj (graph_adj_edge (P.power T) e)
  let v (j : Fin T) := f (.inr (j, i₀))
  have hv : Function.Injective v := by
    intro j k he
    have he' : (Sum.inr (j, i₀) : (P.power T).V) = .inr (k, i₀) := f.injective he
    exact congrArg Prod.fst (Sum.inr.inj he')
  have hdeg : (specialize c R).totalDegree + (small P - 1) ≤ n := by
    have hd := specialize_degree c R
    dsimp only [n]
    omega
  obtain ⟨i, js, hn⟩ := select_copies (specialize c R) hc hdeg v hv (Nat.lt_succ_self _)
  apply hn
  rw [eval_specialize]
  exact works K c ((selectVertices P js).trans f) (fits_select P h hf js) i

end E571.Lower
