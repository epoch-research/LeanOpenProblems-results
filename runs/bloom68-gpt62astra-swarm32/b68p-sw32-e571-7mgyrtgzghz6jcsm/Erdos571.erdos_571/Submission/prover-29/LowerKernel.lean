import Mathlib

open Function Matrix MvPolynomial Finset

namespace Erdos571.KernelPivot

noncomputable section

variable {W K : Type} [Field K]

lemma delta_at {ι : Type} [Fintype ι] (x : ι → W → K) (hx : Injective x) (i : ι) :
    ∃ p : MvPolynomial W K, p.totalDegree ≤ Fintype.card ι ∧
      eval (x i) p ≠ 0 ∧ ∀ j, j ≠ i → eval (x j) p = 0 := by
  classical
  let T := univ.erase i
  have d (j : T) : ∃ w, x i w ≠ x j.val w := by
    by_contra! h
    exact (mem_erase.mp j.prop).1 (hx (funext h)).symm
  choose w hw using d
  let f (j : T) : MvPolynomial W K := X (w j) - C (x j.val (w j))
  refine ⟨∏ j, f j, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ j, (f j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : T, 1 := sum_le_sum (fun j _ ↦ (totalDegree_sub _ _).trans (by simp))
      _ ≤ Fintype.card ι := by simpa [T] using card_le_card (erase_subset i (univ : Finset ι))
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa [f] using sub_ne_zero.mpr (hw j)
  · intro j hj
    rw [map_prod]; apply prod_eq_zero (mem_univ (⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩ : T))
    simp [f]

variable [Fintype W]

abbrev MI (W : Type) [Fintype W] (n : ℕ) := W → Fin (n+1)

def feat {R : Type} [CommSemiring R] {n : ℕ} (v : W → R) (m : MI W n) : R :=
  ∏ w, v w ^ (m w).val

@[simp] lemma feat_hom {R R' : Type} [CommSemiring R] [CommSemiring R']
    (h : R →+* R') {n : ℕ} (v : W → R) (m : MI W n) :
    h (feat v m) = feat (h ∘ v) m := by simp [feat]

private lemma polynomial_vector_span {ι : Type} [Fintype ι] (v : ι → W → K) {n : ℕ}
    (p : MvPolynomial W K) (hp : p.totalDegree ≤ n) : (fun i ↦ eval (v i) p) ∈
      Submodule.span K (Set.range (fun m : MI W n ↦ fun i ↦ feat (v i) m)) := by
  classical
  let F (s : W →₀ ℕ) (i : ι) := eval (v i) (monomial s (coeff s p))
  have h : (fun i ↦ eval (v i) p) = ∑ s ∈ p.support, F s := by
    funext i; simp [F, ← map_sum]
  rw [h]
  apply Submodule.sum_mem
  intro s hs
  let m (w : W) : Fin (n+1) := ⟨s w, Nat.lt_succ_of_le ((le_degreeOf_of_mem_support w hs).trans
      ((degreeOf_le_totalDegree _ _).trans hp))⟩
  have h' : F s = (coeff s p) • (fun i ↦ feat (v i) m) := by
    funext i; simp only [F, monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod, map_pow, eval_X,
      m, Pi.smul_apply, smul_eq_mul, feat]
    congr 1
    apply Finset.prod_subset (subset_univ _)
    intro w _ hn; simp [Finsupp.notMem_support_iff.mp hn]
  rw [h']
  exact Submodule.smul_mem _ _ <| Submodule.subset_span (Set.mem_range_self _)

lemma exists_pivot {n : ℕ} (v : Fin n → W → K) (hv : Injective v) :
    ∃ e : Fin n ↪ MI W n, (Matrix.of fun i j ↦ feat (v i) (e j)).det ≠ 0 := by
  classical
  let col (m : MI W n) (i : Fin n) := feat (v i) m
  have hs : Submodule.span K (Set.range col) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hpi, hpo⟩ := delta_at v hv i
    have he : (Pi.basisFun K (Fin n)) i = (eval (v i) p)⁻¹ • (fun j ↦ eval (v j) p) := by
      ext j
      by_cases h : j=i <;> simp_all [Pi.basisFun_apply]
    rw [he]
    exact Submodule.smul_mem _ _ (polynomial_vector_span v p (by simpa using hp))
  obtain ⟨κ, a, ha, hs', hli⟩ := exists_linearIndependent' K col
  let := Fintype.ofInjective a ha
  let b := Module.Basis.mk hli (le_of_eq (hs'.trans hs).symm)
  have hc : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b]; simp
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨e.toEmbedding.trans ⟨a,ha⟩, ?_⟩
  refine isUnit_iff_ne_zero.mp <| (Matrix.isUnit_iff_isUnit_det _).mp <|
    Matrix.linearIndependent_cols_iff_isUnit.mp ?_
  exact hli.comp e e.injective

lemma finite_relation {ι I : Type} [Fintype ι] [Fintype I] (k : Type) [Field k]
    (J : I → Type) [∀ i, Fintype (J i)] (z : (i : I) → ι → MvPolynomial (J i) k)
    (h : ∀ i, Fintype.card (J i) < Fintype.card ι) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ i, aeval (z i) P = 0 := by
  classical
  have dep (i : I) : ¬ AlgebraicIndependent k (z i) := by
    intro ha
    have := ha.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
      Cardinal.mk_fintype, Nat.cast_le] at this
    exact (h i).not_ge this
  have dp (i : I) : ∃ P : MvPolynomial ι k, aeval (z i) P = 0 ∧ P ≠ 0 := by
    by_contra! H
    exact dep i (algebraicIndependent_iff.mpr H)
  choose P hz hn using dp
  refine ⟨∏ i, P i, prod_ne_zero_iff.mpr (fun i _ ↦ hn i), fun i ↦ ?_⟩
  rw [map_prod]; exact prod_eq_zero (mem_univ i) (hz i)

private lemma uniform_degree {ι k : Type} [Field k] (P : MvPolynomial ι k) :
    ∃ D : ℕ, ∀ (K τ : Type) [Field K] [Algebra k K] (f : ι → MvPolynomial τ K),
      (∀ i, (f i).totalDegree ≤ 1) → (eval₂Hom (C.comp (algebraMap k K)) f P).totalDegree ≤ D := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨0, by intros; simp⟩
  | add p q hp hq =>
    obtain ⟨D,hD⟩ := hp; obtain ⟨E,hE⟩ := hq
    refine ⟨max D E, ?_⟩
    intro K τ _ _ f hf
    rw [map_add]; exact (totalDegree_add ..).trans (max_le_max (hD _ _ f hf) (hE _ _ f hf))
  | mul_X p i hp =>
    obtain ⟨D,hD⟩ := hp
    refine ⟨D+1, ?_⟩
    intro K τ _ _ f hf
    simp only [map_mul, coe_eval₂Hom, eval₂_X]; exact (totalDegree_mul ..).trans (Nat.add_le_add (hD _ _ f hf) (hf i))

lemma specialize_nonzero {Cidx L k : Type} [Fintype Cidx] [Fintype L] [Field k]
    (P : MvPolynomial (Cidx ⊕ L) k) (hP : P ≠ 0) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], D < Fintype.card K →
      ∃ c : Cidx → K, ∃ Q : MvPolynomial L K, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
        ∀ z : L → K, eval z Q = aeval (Sum.elim c z) P := by
  classical
  obtain ⟨D,hD⟩ := uniform_degree P
  refine ⟨D, ?_⟩
  intro K _ _ _ hK
  let A := algebraMap k K
  let Q' := map A P
  have hdeg : Q'.totalDegree ≤ D := by
    dsimp only [Q']; rw [map_eq_eval₂Hom_C_comp]; exact hD K (Cidx⊕L) X (fun _ ↦ (totalDegree_X _).le)
  have hQ' : Q' ≠ 0 := by
    intro hz
    exact hP (map_injective _ A.injective (hz.trans (map_zero _).symm))
  obtain ⟨v,hv⟩ : ∃ v, eval v Q' ≠ 0 := by
    by_contra! hn
    exact hQ' <| eq_zero_of_eval_eq_zero _ _ Q' hn <| restrictTotalDegree_le_restrictDegree _ _ _
      ((mem_restrictTotalDegree ..).mpr (by omega))
  let c := v ∘ Sum.inl
  let f : Cidx ⊕ L → MvPolynomial L K := Sum.elim (C ∘ c) X
  let Q := eval₂Hom (C.comp A) f P
  have hq (z : L → K) : eval z Q = aeval (Sum.elim c z) P := by
    rw [aeval_def]; change eval z (eval₂ (C.comp A) f P) = _
    rw [eval_eval₂]; congr 1
    · ext i; simp [A]
    · funext i; cases i <;> simp [f]
  refine ⟨c,Q, ?_, hD K L f (fun i ↦ by cases i <;> simp [f]), hq⟩
  intro hz
  have hv' := hq (v ∘ Sum.inr)
  have hv'' : Sum.elim c (v ∘ Sum.inr) = v := by ext (i|i) <;> rfl
  rw [hz, map_zero, hv'', aeval_def, eval₂_eq_eval_map] at hv'
  exact hv hv'.symm

abbrev Rest {n : ℕ} {B : Type} (e : Fin n ↪ B) := { b : B // b ∉ Set.range e }

def splitCols {n : ℕ} {B : Type} (e : Fin n ↪ B) : Fin n ⊕ Rest e ≃ B := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

@[simp] lemma splitCols_left {n : ℕ} {B : Type} (e : Fin n ↪ B) (i : Fin n) :
    splitCols e (.inl i) = e i := rfl
@[simp] lemma splitCols_right {n : ℕ} {B : Type} (e : Fin n ↪ B) (b : Rest e) :
    splitCols e (.inr b) = b.val := rfl

lemma compress {k U A B L : Type} [Field k] [Fintype B] {n : ℕ} (e : Fin n ↪ B)
    (M : Fin n → B → MvPolynomial U k) (s : Fin n → A → MvPolynomial U k)
    (z : L → MvPolynomial U k) :
    ∃ ψ : (B×A) ⊕ L → MvPolynomial (U ⊕ ((Rest e × A) ⊕ Unit)) k,
      ∀ (K : Type) [Field K] [Algebra k K] (v : U → K) (c : B×A → K),
        (Matrix.of fun i j ↦ aeval v (M i (e j))).det ≠ 0 →
        (∀ i a, ∑ b, aeval v (M i b) * c (b,a) = aeval v (s i a)) →
        ∃ θ : U ⊕ ((Rest e × A) ⊕ Unit) → K, ∀ l,
          aeval θ (ψ l) = (Sum.elim c (fun t ↦ aeval v (z t))) l := by
  classical
  let J := U ⊕ ((Rest e × A) ⊕ Unit)
  let α := MvPolynomial J k
  let up : MvPolynomial U k →ₐ[k] α := rename Sum.inl
  let M₀ := Matrix.of (fun i j ↦ up (M i (e j)))
  let c₁ (q : Rest e × A) : α := X (.inr (.inl q))
  let inv : α := X (.inr (.inr ()))
  let rhs (a : A) (i : Fin n) : α := up (s i a) - ∑ b : Rest e, up (M i b.val) * c₁ (b,a)
  let c₀ (a : A) (i : Fin n) : α := inv * dotProduct (M₀.adjugate i) (rhs a)
  let C (q : B×A) : α := ((Sum.elim (c₀ q.2) (fun b ↦ c₁ (b,q.2))) ((splitCols e).symm q.1))
  refine ⟨Sum.elim C (fun l ↦ up (z l)), ?_⟩
  intro K _ _ v c hn hc
  let P := Matrix.of (fun i j ↦ aeval v (M i (e j)))
  let θ : J → K := Sum.elim v (Sum.elim (fun q ↦ c (q.1.val,q.2)) (fun _ ↦ P.det⁻¹))
  have hup (P : MvPolynomial U k) : aeval θ (up P) = aeval v P := by dsimp only [up]; rw [aeval_rename]; rfl
  have hc₁ (r : Rest e) (a : A) : aeval θ (c₁ (r,a)) = c (r.val,a) := by simp [c₁,θ]
  have htail (a : A) : (fun i ↦ aeval θ (rhs a i)) = P *ᵥ (fun q ↦ c (e q,a)) := by
    ext i
    simp only [rhs, map_sub, map_sum, map_mul, hup, hc₁]
    rw [sub_eq_iff_eq_add, ← hc, ← (splitCols e).sum_comp (fun b ↦ aeval v (M i b) * c (b,a)),
      Fintype.sum_sum_type]
    rfl
  have hMat : (aeval θ).mapMatrix M₀ = P := Matrix.ext (fun i j ↦ hup _)
  have hAdj (i j) : aeval θ (M₀.adjugate i j) = P.adjugate i j := by
    change (aeval θ).mapMatrix M₀.adjugate i j = _
    rw [AlgHom.map_adjugate, hMat]
  have hc₀ (a : A) (i : Fin n) : aeval θ (c₀ a i) = c (e i,a) := by
    have hinv : aeval θ inv = P.det⁻¹ := by simp [θ,inv]
    simp only [c₀, map_mul, hinv, dotProduct, map_sum, hAdj]
    change P.det⁻¹ * (P.adjugate *ᵥ (fun t ↦ aeval θ (rhs a t))) i = _
    rw [htail, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    simp [hn,P]
  refine ⟨θ, ?_⟩
  rintro (⟨b,a⟩ | l)
  · obtain ⟨q, rfl⟩ := (splitCols e).surjective b
    cases q with
    | inl i =>
      simp only [Sum.elim_inl, C, Equiv.symm_apply_apply]
      rw [splitCols_left]; exact hc₀ _ _
    | inr r =>
      simp only [Sum.elim_inr,Sum.elim_inl, C,Equiv.symm_apply_apply]
      rw [splitCols_right]; exact hc₁ _ _
  · exact hup (z l)

theorem host_kernel_field (k S A V L : Type) [Field k] [Fintype S] [Fintype A] [Fintype V]
    [Fintype L] (n : ℕ)
    (hd : Fintype.card V * (Fintype.card S + Fintype.card A) + 1 <
      n * Fintype.card A + Fintype.card L) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], D < Fintype.card K →
      ∃ (f : ((S ⊕ A) → K) → (S → K) → A → K) (Q : MvPolynomial L K),
        Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ (g : V → (S ⊕ A) → K) (src dst : Fin n → V),
        Function.Injective (fun i ↦ (g (src i), fun s ↦ g (dst i) (.inl s))) →
        (∀ i a, f (g (src i)) (fun s ↦ g (dst i) (.inl s)) a = g (dst i) (.inr a)) →
        ∀ sel : L → V × (S ⊕ A), MvPolynomial.eval (fun l ↦ g (sel l).1 (sel l).2) Q = 0 := by
  classical
  let W := (S ⊕ A) ⊕ S
  let B := MI W n
  let T := V × (S ⊕ A)
  let I := (Fin n ↪ B) × (Fin n → V) × (Fin n → V) × (L → T)
  let J (t : I) := T ⊕ ((Rest t.1 × A) ⊕ Unit)
  let M (src dst : Fin n → V) (i : Fin n) (m : B) : MvPolynomial T k :=
    feat (Sum.elim (fun b ↦ X (src i,b)) (fun s ↦ X (dst i,.inl s))) m
  let s (dst : Fin n → V) (i : Fin n) (a : A) : MvPolynomial T k := X (dst i,.inr a)
  let z (sel : L → T) (l : L) : MvPolynomial T k := X (sel l)
  choose ψ hψ using (fun t : I ↦ compress t.1 (M t.2.1 t.2.2.1) (s t.2.2.1) (z t.2.2.2))
  have hdim (t : I) : Fintype.card (J t) < Fintype.card ((B × A) ⊕ L) := by
    have hB : Fintype.card B = n + Fintype.card (Rest t.1) := by simpa using
      (Fintype.card_congr (splitCols t.1)).symm
    simp only [J, T, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
      hB, Nat.add_mul]
    omega
  obtain ⟨P,hP,hzero⟩ := finite_relation k J ψ hdim
  obtain ⟨D,hD⟩ := specialize_nonzero P hP
  refine ⟨D, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c,Q,hQ,hQD,hQeval⟩ := hD K hK
  let f (x : S ⊕ A → K) (u : S → K) (a : A) := ∑ m : B, feat (Sum.elim x u) m * c (m,a)
  refine ⟨f,Q,hQ,hQD,?_⟩
  intro g src dst hin hf sel
  let v (t : T) := g t.1 t.2
  let E (i : Fin n) : W → K := Sum.elim (g (src i)) (fun s ↦ g (dst i) (.inl s))
  have hi : Injective E := by
    intro i i' h
    apply hin
    exact Prod.ext (funext fun b ↦ congrFun h (.inl b)) (funext fun q ↦ congrFun h (.inr q))
  obtain ⟨e,he⟩ := exists_pivot E hi
  let t : I := ⟨e,src,dst,sel⟩
  have hM (i m) : aeval v (M src dst i m) = feat (E i) m := by
    simp only [M, feat, map_prod, map_pow]
    apply prod_congr rfl
    rintro (b|s) _ <;> simp [v, E]
  obtain ⟨θ,hθ⟩ := hψ t K v c (by simpa only [t, hM] using he) (by
    intro i a; simpa only [t, hM,s,aeval_X] using hf i a)
  specialize hzero t
  have H := congrArg (fun p : MvPolynomial (J t) k ↦ aeval θ p) hzero
  change aeval θ (bind₁ (ψ t) P) = (aeval θ) 0 at H
  rw [aeval_bind₁, map_zero] at H
  simp_rw [hθ] at H
  exact (hQeval _).trans (by simpa [t,z,v] using H)

end

end Erdos571.KernelPivot

namespace Erdos571.Lower

theorem host_kernel (S A V L : Type) [Fintype S] [Fintype A] [Fintype V] [Fintype L]
    (n p : ℕ) [Fact p.Prime] (_hp : n*n < p)
    (hd : Fintype.card V * (Fintype.card S + Fintype.card A) + 1 <
      n * Fintype.card A + Fintype.card L) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K], D < Fintype.card K →
      ∃ (f : ((S ⊕ A) → K) → (S → K) → A → K) (Q : MvPolynomial L K),
        Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ (g : V → (S ⊕ A) → K) (src dst : Fin n → V),
        Function.Injective (fun i ↦ (g (src i), fun s ↦ g (dst i) (.inl s))) →
        (∀ i a, f (g (src i)) (fun s ↦ g (dst i) (.inl s)) a = g (dst i) (.inr a)) →
        ∀ sel : L → V × (S ⊕ A), MvPolynomial.eval (fun l ↦ g (sel l).1 (sel l).2) Q = 0 :=
  Erdos571.KernelPivot.host_kernel_field (ZMod p) S A V L n hd

end Erdos571.Lower
