import Mathlib

/-! # An exceptional-set lemma for lines incident to a polynomial wall

Every line can mark at most `f.totalDegree` parameter values so that, at every
wall point, the directions of all *unmarked* incident lines lie in a common
proper linear hyperplane. No nonsingularity or reducedness is assumed.
-/

noncomputable section

namespace Erdos1083.WallJump

open MvPolynomial

variable {σ k : Type*} [Field k]

/-- Evaluate a multivariate polynomial on the parametrization `a + t • v`. -/
def restrictLine (a v : σ → k) : MvPolynomial σ k →+* Polynomial k :=
  eval₂Hom Polynomial.C fun i ↦ Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)

@[simp] theorem restrictLine_C (a v : σ → k) (b : k) :
    restrictLine a v (C b) = Polynomial.C b := eval₂_C ..

@[simp] theorem restrictLine_X (a v : σ → k) (i : σ) :
    restrictLine a v (X i) = Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i) :=
  eval₂_X ..

theorem eval_restrictLine (f : MvPolynomial σ k) (a v : σ → k) (t : k) :
    (restrictLine a v f).eval t = eval (a + t • v) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    simp [hp]
    left
    exact mul_comm ..

theorem natDegree_restrictLine_le (f : MvPolynomial σ k) (a v : σ → k) :
    (restrictLine a v f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [restrictLine, eval₂Hom_monomial]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le ..).trans ?_)
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (le_totalDegree hm)
  refine Polynomial.natDegree_pow_le.trans ?_
  have h : (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  simpa using Nat.mul_le_mul_left (m i) h

variable [Fintype σ]

theorem derivative_restrictLine (f : MvPolynomial σ k) (a v : σ → k) :
    Polynomial.derivative (restrictLine a v f) = ∑ i, Polynomial.C (v i) * restrictLine a v (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, mul_add,
      Finset.sum_add_distrib, restrictLine_X,
      Polynomial.derivative_C, Polynomial.derivative_X, one_mul, mul_zero, add_zero]
    simp [pderiv_X, Pi.single_apply, mul_assoc, Finset.sum_mul, apply_ite]
    ring

variable [CharZero k]

private theorem exists_pderiv_ne_zero (f : MvPolynomial σ k) (hf : f.totalDegree ≠ 0) :
    ∃ i, pderiv i f ≠ 0 := by
  classical
  by_contra! h
  apply hf
  rw [totalDegree_eq_zero_iff_eq_C]
  ext m
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
  have hcoeff := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h i, coeff_zero, Finsupp.sub_add_single_one_cancel hi] at hcoeff
  have hpos (n : ℕ) : (n : k) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  simpa [coeff_C, Ne.symm hm] using (mul_eq_zero.mp hcoeff.symm).resolve_right (hpos _)

omit [Fintype σ] [CharZero k] in
private theorem totalDegree_pderiv_lt {f : MvPolynomial σ k} (hf : 0 < f.totalDegree) (i : σ) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  change (pderiv i f).support.sup _ < f.totalDegree
  refine (Finset.sup_lt_iff hf).2 ?_
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single i 1 ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have H := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at H
  simpa using H

/-- The marked values may be chosen for *all* parametrized lines simultaneously.
At each zero of `f` there is a single nonzero covector annihilating the
unmarked incident directions. Works in arbitrary characteristic-zero fields.
-/
theorem exists_line_jumps (f : MvPolynomial σ k) (hf : f ≠ 0) :
    ∃ J : (σ → k) → (σ → k) → Finset k,
      (∀ a v, (J a v).card ≤ f.totalDegree) ∧
      ∀ x, eval x f = 0 → ∃ w : σ → k, w ≠ 0 ∧
        ∀ a v t, a + t • v = x → t ∉ J a v → ∑ i, w i * v i = 0 := by
  classical
  by_cases hd : f.totalDegree = 0
  · refine ⟨fun _ _ ↦ ∅, by simp, ?_⟩
    intro x hx
    have he := totalDegree_eq_zero_iff_eq_C.mp hd
    rw [he,eval_C] at hx
    exact False.elim <| hf (he.trans (hx ▸ C_0))
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero f hd
  have hlt := totalDegree_pderiv_lt (Nat.pos_of_ne_zero hd) i
  obtain ⟨J, hJ, hwall⟩ := exists_line_jumps (pderiv i f) hi
  let JJ a v := if restrictLine a v f = 0 then J a v else (restrictLine a v f).roots.toFinset
  refine ⟨JJ, ?_, ?_⟩
  · intro a v
    dsimp only [JJ]
    split_ifs
    · exact (hJ ..).trans hlt.le
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (natDegree_restrictLine_le ..))
  · intro x hx
    have hrestrict {a v : σ → k} {t : k} (ht : a + t • v = x) (hn : t ∉ JJ a v) :
        restrictLine a v f = 0 := by
      by_contra hr
      exact hn <| by simpa [JJ, hr, Polynomial.mem_roots hr, Polynomial.IsRoot, eval_restrictLine, ht] using hx
    by_cases hdx : eval x (pderiv i f) = 0
    · obtain ⟨w, hw, hl⟩ := hwall x hdx
      refine ⟨w, hw, ?_⟩
      intro a v t ht hn
      exact hl a v t ht (by simpa [JJ, hrestrict ht hn] using hn)
    · refine ⟨fun j ↦ eval x (pderiv j f), ?_, ?_⟩
      · exact fun h ↦ hdx (congrFun h i)
      · intro a v t ht hn
        have h := derivative_restrictLine f a v
        rw [hrestrict ht hn, Polynomial.derivative_zero] at h
        have he := congrArg (Polynomial.eval t) h
        simpa [Polynomial.eval_finsetSum, eval_restrictLine, ht, mul_comm] using he.symm
termination_by f.totalDegree

variable {ι : Type*}

/-- Geometric (rather than parametric) exceptional sets for a line arrangement. -/
theorem exists_marked_points (f : MvPolynomial σ k) (hf : f ≠ 0) (a v : ι → σ → k) :
    ∃ J : ι → Finset (σ → k),
      (∀ l, (J l).card ≤ f.totalDegree) ∧
      ∀ x, eval x f = 0 → ∃ w : σ → k, w ≠ 0 ∧
        ∀ l, (∃ t : k, a l + t • v l = x) → x ∉ J l → ∑ i, w i * v l i = 0 := by
  classical
  obtain ⟨j, hj, hplane⟩ := exists_line_jumps f hf
  refine ⟨fun l ↦ (j (a l) (v l)).image (fun t ↦ a l + t • v l),
    fun l ↦ Finset.card_image_le.trans (hj ..), ?_⟩
  intro x hx
  obtain ⟨w, hw, h⟩ := hplane x hx
  refine ⟨w,hw,?_⟩
  rintro l ⟨t,ht⟩ hnot
  exact h _ _ t ht (fun hmem ↦ hnot (Finset.mem_image.mpr ⟨t,hmem,ht⟩))

private theorem clippedPairs_le [DecidableEq ι] (I J : Finset ι) (E : Finset (ι × ι))
    (hj : J ⊆ I) (he : E ⊆ I ×ˢ I) (T : ℕ) (ht : 2*T ≤ I.card)
    (hc : T < (I \ J).card → ∀ e ∈ E, e.1 ∈ J ∨ e.2 ∈ J) :
    E.card ≤ 2*I.card*J.card := by
  by_cases h : T < (I \ J).card
  · have hsub : E ⊆ (I ×ˢ J) ∪ (J ×ˢ I) := by
      intro e hmem
      obtain ⟨hi,hi'⟩ := Finset.mem_product.mp (he hmem)
      rcases hc h e hmem with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1,hi'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi,h2⟩)
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le ..
      _ = _ := by simp only [Finset.card_product]; ring
  · have hcard := Finset.card_sdiff_add_card_eq_card hj
    have hle : I.card ≤ 2*J.card := by omega
    calc
      _ ≤ _ := Finset.card_le_card he
      _ = I.card*I.card := Finset.card_product ..
      _ ≤ I.card*(2*J.card) := Nat.mul_le_mul_left _ hle
      _ = _ := by ring

/-- Count good pairs of incident lines on a wall. At each wall point assume
that the `I x` incident lines number between `2*T` and `r`; every collection
of more than `T` of them whose directions share a hyperplane has no retained
pair. Then the total number of retained *ordered* pairs is at most
`2*r*L.card*f.totalDegree`. The line labels and incidence sets need not be
maximal; geometric lines may have arbitrary parameterizations. -/
theorem wall_goodPairs_le [DecidableEq ι]
    (f : MvPolynomial σ k) (hf : f ≠ 0) (a v : ι → σ → k)
    (P : Finset (σ → k)) (L : Finset ι) (I : (σ → k) → Finset ι)
    (E : (σ → k) → Finset (ι × ι)) (T r : ℕ)
    (hwall : ∀ x ∈ P, eval x f = 0)
    (hI : ∀ x ∈ P, I x ⊆ L)
    (hInc : ∀ x ∈ P, ∀ l ∈ I x, ∃ t : k, a l + t • v l = x)
    (hE : ∀ x ∈ P, E x ⊆ I x ×ˢ I x)
    (hr : ∀ x ∈ P, 2*T ≤ (I x).card ∧ (I x).card ≤ r)
    (hclip : ∀ x ∈ P, ∀ U ⊆ I x, ∀ w : σ → k, w ≠ 0 →
      (∀ l ∈ U, ∑ i, w i * v l i = 0) → T < U.card →
      ∀ e ∈ E x, e.1 ∉ U ∨ e.2 ∉ U) :
    ∑ x ∈ P, (E x).card ≤ 2*r*L.card*f.totalDegree := by
  classical
  obtain ⟨J, hJ, hplane⟩ := exists_marked_points f hf a v
  let mark x := (I x).filter (fun l ↦ x ∈ J l)
  have hmarks : ∑ x ∈ P, (mark x).card ≤ L.card * f.totalDegree := by
    calc
      _ ≤ ∑ x ∈ P, (L.filter fun l ↦ x ∈ J l).card := by
        apply Finset.sum_le_sum; intro x hx
        exact Finset.card_le_card <| Finset.filter_subset_filter _ (hI x hx)
      _ = ∑ l ∈ L, (P.filter fun x ↦ x ∈ J l).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ _l ∈ L, f.totalDegree := by
        apply Finset.sum_le_sum; intro l _
        exact (Finset.card_le_card (fun x h ↦ (Finset.mem_filter.mp h).2)).trans (hJ l)
      _ = _ := by simp
  calc
    _ ≤ ∑ x ∈ P, 2*r*(mark x).card := by
      apply Finset.sum_le_sum; intro x hx
      refine (clippedPairs_le (I x) (mark x) (E x) (Finset.filter_subset ..) (hE x hx) T
        (hr x hx).1 ?_).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hr x hx).2))
      obtain ⟨w, hw, h⟩ := hplane x (hwall x hx)
      have hu : ∀ l ∈ I x \ mark x, ∑ i, w i * v l i = 0 := by
        intro l hl
        obtain ⟨hil, hn⟩ := Finset.mem_sdiff.mp hl
        exact h l (hInc x hx l hil) (fun hm ↦ hn (Finset.mem_filter.mpr ⟨hil,hm⟩))
      intro hbig e he
      have hii := Finset.mem_product.mp (hE x hx he)
      rcases hclip x hx _ Finset.sdiff_subset w hw hu hbig e he with h1 | h2
      · exact Or.inl (by_contra fun h' ↦ h1 (Finset.mem_sdiff.mpr ⟨hii.1,h'⟩))
      · exact Or.inr (by_contra fun h' ↦ h2 (Finset.mem_sdiff.mpr ⟨hii.2,h'⟩))
    _ = 2*r*(∑ x ∈ P, (mark x).card) := (Finset.mul_sum ..).symm
    _ ≤ 2*r*(L.card*f.totalDegree) := Nat.mul_le_mul_left _ hmarks
    _ = _ := by ring

end Erdos1083.WallJump
