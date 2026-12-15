import FormalConjecturesUtil

/-!
# Bounding the number of components of a polynomial nonvanishing set

We perturb a polynomial so that each of the specified components contributes an
interior maximum. The critical point equations have pure powers as their leading
terms. We count their solutions by reducing polynomial functions to the span of
monomials with bounded individual exponents.
-/

open MvPolynomial Finset

namespace Erdos1083

namespace Components

variable {J ι : Type}

/-- Polynomial interpolation on a finite family of distinct points. -/
private theorem interpolate [Fintype ι] (v : ι → J → ℝ) (hv : Function.Injective v)
    (f : ι → ℝ) : ∃ p : MvPolynomial J ℝ, ∀ a, eval (v a) p = f a := by
  classical
  have sep (a b : ι) : ∃ p : MvPolynomial J ℝ,
      eval (v a) p = 1 ∧ (a ≠ b → eval (v b) p = 0) := by
    by_cases hab : a = b
    · exact ⟨1, map_one _, fun h => (h hab).elim⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv.ne hab)
    refine ⟨C ((v a j - v b j)⁻¹) * (X j - C (v b j)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hj]
    · simp
  choose q hq hq' using sep
  refine ⟨∑ a, C (f a) * ∏ b, q a b, fun b => ?_⟩
  simp only [map_sum, map_mul, map_prod, eval_C]
  rw [Fintype.sum_eq_single b]
  · simp [hq]
  · intro a hab
    rw [prod_eq_zero (mem_univ b) (hq' a b hab), mul_zero]

/-- For a system `X j ^ d = q j` with the right hand sides of lower total
degree, there are at most `d ^ card J` distinct solutions. -/
private theorem power_system_bound [Fintype J] [Fintype ι] (d : ℕ)
    (q : J → MvPolynomial J ℝ) (hq : ∀ j, (q j).totalDegree < d)
    (v : ι → J → ℝ) (hv : Function.Injective v)
    (he : ∀ a j, v a j ^ d = eval (v a) (q j)) :
    Fintype.card ι ≤ d ^ Fintype.card J := by
  classical
  let E : MvPolynomial J ℝ →ₐ[ℝ] (ι → ℝ) :=
    AlgHom.pi (A := fun _ : ι => ℝ) fun a => aeval (v a)
  have ev (p : MvPolynomial J ℝ) (a : ι) : E p a = eval (v a) p := by
    change aeval (v a) p = _
    rw [aeval_eq_eval]
  have red (j : J) : E (X j ^ d) = E (q j) := by
    funext a
    rw [ev, ev, map_pow, eval_X, he]
  let g (e : J → Fin d) :=
    E (monomial (Finsupp.equivFunOnFinite.symm fun j => (e j).val) 1)
  let S := Submodule.span ℝ (Set.range g)
  have hall (p : MvPolynomial J ℝ) : E p ∈ S := by
    induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
    | h n ih =>
      rw [p.as_sum, map_sum]
      apply S.sum_mem
      intro m hm
      by_cases small : ∀ j, m j < d
      · have hmem : E (monomial m 1) ∈ S := by
          apply Submodule.subset_span
          refine ⟨fun j => ⟨m j, small j⟩, ?_⟩
          change E (monomial (Finsupp.equivFunOnFinite.symm ⇑m) 1) = _
          rw [Finsupp.equivFunOnFinite_symm_coe]
        simpa only [← map_smul, smul_monomial, smul_eq_mul, mul_one] using
          S.smul_mem (coeff m p) hmem
      · push Not at small
        obtain ⟨j, hj⟩ := small
        obtain ⟨t, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hj)
        have hle := (le_totalDegree hm).trans_eq hn
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at hle
        rw [monomial_single_add, map_mul, red, ← map_mul]
        apply ih _ _ _ rfl
        refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
        exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (hq j) (totalDegree_monomial_le _ _)) hle
  have htop : S = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro f
    obtain ⟨p, hp⟩ := interpolate v hv f
    rw [show f = E p by funext a; rw [ev, hp]]
    exact hall p
  have hdim : Module.finrank ℝ S ≤ Fintype.card (J → Fin d) := finrank_range_le_card g
  rwa [htop, finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] at hdim

/-- On a coordinate line the formal partial derivative computes the usual
one-variable derivative. -/
private theorem hasDerivAt_update [DecidableEq J] (x : J → ℝ) (i : J)
    (p : MvPolynomial J ℝ) :
    HasDerivAt (fun t => eval (Function.update x i t) p) (eval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (x i) a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    have hX : HasDerivAt (fun t => Function.update x i t j) (eval x (pderiv i (X j))) (x i) := by
      by_cases h : j = i
      · subst j
        simpa only [Function.update_self, pderiv_X_self, map_one] using hasDerivAt_id' (x i)
      · simpa only [Function.update_of_ne h, pderiv_X_of_ne h, map_zero] using
          hasDerivAt_const (x i) (x j)
    simpa only [pderiv_mul, map_add, map_mul, eval_X, Function.update_eq_self] using hp.fun_mul hX

private theorem pderiv_localMax {x : J → ℝ} {p : MvPolynomial J ℝ}
    (hx : IsLocalMax (fun z => eval z p) x) (i : J) : eval x (pderiv i p) = 0 := by
  classical
  have hc : Continuous (Function.update x i) := continuous_const.update i continuous_id
  have h : IsLocalMax (fun z => eval z p) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hx
  exact (h.comp_continuous hc.continuousAt).hasDerivAt_eq_zero (hasDerivAt_update x i p)

private theorem totalDegree_pderiv_le (i : J) (p : MvPolynomial J ℝ) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have h : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have hdeg := le_totalDegree h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdeg
  exact le_trans (Nat.le_add_right _ _) hdeg

/-- The high pure powers make the critical point equations a system to which
`power_system_bound` applies. -/
private theorem count_maxima [Fintype J] [Fintype ι] (d : ℕ) (Q : MvPolynomial J ℝ)
    (hQ : Q.totalDegree < d) (v : ι → J → ℝ) (hv : Function.Injective v)
    (hm : ∀ a, IsLocalMax (fun z => eval z (Q - ∑ j : J, X j ^ (d + 1))) (v a)) :
    Fintype.card ι ≤ d ^ Fintype.card J := by
  have hc : (↑(d + 1) : ℝ) ≠ 0 := by positivity
  refine power_system_bound d (fun i => C ((↑(d + 1) : ℝ)⁻¹) * pderiv i Q) ?_ v hv ?_
  · intro i
    refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    exact lt_of_le_of_lt (totalDegree_pderiv_le i Q) hQ
  · intro a i
    have ht : pderiv i (∑ j : J, (X j : MvPolynomial J ℝ) ^ (d + 1)) =
        (↑(d + 1) : MvPolynomial J ℝ) * X i ^ d := by
      rw [map_sum, Fintype.sum_eq_single i]
      · rw [pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel]
      · intro j hji
        rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
    have h := pderiv_localMax (hm a) i
    rw [map_sub, ht, map_sub, map_mul, map_natCast, map_pow, eval_X, sub_eq_zero] at h
    rw [map_mul, eval_C, h, inv_mul_cancel_left₀ hc]

/-- A positive component bounded by a compact set contains an ambient local
maximum: maximize on its closure, and use that the component is relatively
closed in the positive set. -/
private theorem exists_localMax (H : MvPolynomial J ℝ) (K : Set (J → ℝ)) (hK : IsCompact K)
    (hb : {z | 0 < eval z H} ⊆ K) {x : J → ℝ} (hx : 0 < eval x H) :
    ∃ y ∈ connectedComponentIn {z | 0 < eval z H} x, IsLocalMax (fun z => eval z H) y := by
  let U := {z | 0 < eval z H}
  let A := connectedComponentIn U x
  have hxA : x ∈ A := mem_connectedComponentIn hx
  have hAU : A ⊆ U := connectedComponentIn_subset _ _
  have hA : IsCompact (closure A) := hK.closure_of_subset (hAU.trans hb)
  obtain ⟨y, hy, hmax⟩ := hA.exists_isMaxOn ⟨x, subset_closure hxA⟩ H.continuous_eval.continuousOn
  have hyU : y ∈ U := lt_of_lt_of_le hx (isMaxOn_iff.mp hmax x (subset_closure hxA))
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hp : IsPreconnected (closure A ∩ U) :=
    hAc.subset_closure (Set.subset_inter subset_closure hAU) Set.inter_subset_left
  have hyA : y ∈ A := hp.subset_connectedComponentIn
    ⟨subset_closure hxA, hx⟩ Set.inter_subset_right ⟨hy, hyU⟩
  have hopen : IsOpen U := isOpen_lt continuous_const H.continuous_eval
  exact ⟨y, hyA, (hmax.on_subset subset_closure).isLocalMax
    (hopen.connectedComponentIn.mem_nhds hyA)⟩

/-- Choose the radius parameter *after* fixing the pure-power penalty. This
makes the function positive on the samples with no small parameter, while
keeping its whole positive set in a compact box on which we can maximize. -/
private theorem perturbation [Fintype J] (P : MvPolynomial J ℝ) (s : Finset (J → ℝ))
    (hs : ∀ x ∈ s, eval x P ≠ 0) (d : ℕ) (hd : 2 * P.totalDegree + 2 < d)
    (he : Even (d + 1)) :
    ∃ Q : MvPolynomial J ℝ, Q.totalDegree < d ∧
      ∀ x ∈ s, ∃ y ∈ connectedComponentIn {z | eval z P ≠ 0} x,
        IsLocalMax (fun z => eval z (Q - ∑ j : J, X j ^ (d + 1))) y := by
  let f (z : J → ℝ) := (∑ j, z j ^ (d + 1)) / (eval z P) ^ 2 + ∑ j, z j ^ 2
  obtain ⟨r, hr⟩ := (s.finite_toSet.image f).bddAbove
  obtain ⟨R, hR⟩ := exists_gt r
  let Q : MvPolynomial J ℝ := P ^ 2 * (C R - ∑ j : J, X j ^ 2)
  let H := Q - ∑ j : J, X j ^ (d + 1)
  have hQ : Q.totalDegree ≤ 2 * P.totalDegree + 2 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_pow _ _) ?_)
    refine (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    intro j _
    exact (totalDegree_X_pow j _).le
  have formula (z : J → ℝ) : eval z H =
      (eval z P) ^ 2 * (R - ∑ j, z j ^ 2) - ∑ j, z j ^ (d + 1) := by
    simp only [H, Q, map_sub, map_mul, map_pow, eval_C, map_sum, eval_X]
  let K : Set (J → ℝ) := Set.Icc (fun _ => -Real.sqrt R) (fun _ => Real.sqrt R)
  have pos (z : J → ℝ) (hz : 0 < eval z H) : eval z P ≠ 0 ∧ z ∈ K := by
    rw [formula, sub_pos] at hz
    have prod := lt_of_le_of_lt (sum_nonneg fun j _ => he.pow_nonneg (z j)) hz
    have ha : (∑ j, z j ^ 2) < R := lt_of_sub_pos (pos_of_mul_pos_right prod (sq_nonneg _))
    have hb : (eval z P) ^ 2 ≠ 0 := (pos_of_mul_pos_left prod (sub_nonneg.mpr ha.le)).ne'
    have hj (j : J) : z j ^ 2 ≤ R :=
      (single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)).trans ha.le
    exact ⟨fun h => hb (by simp [h]), fun j => Real.neg_sqrt_le_of_sq_le (hj j),
      fun j => Real.le_sqrt_of_sq_le (hj j)⟩
  refine ⟨Q, lt_of_le_of_lt hQ hd, fun x hx => ?_⟩
  have hxH : 0 < eval x H := by
    rw [formula, sub_pos, ← div_lt_iff₀' (sq_pos_of_ne_zero (hs x hx)), lt_sub_iff_add_lt]
    exact lt_of_le_of_lt (hr ⟨x, hx, rfl⟩) hR
  obtain ⟨y, hy, hyl⟩ := exists_localMax H K isCompact_Icc (fun z hz => (pos z hz).2) hxH
  exact ⟨y, connectedComponentIn_mono x (fun z hz => (pos z hz).1) hy, hyl⟩

end Components

/-- The nonvanishing set of a polynomial of total degree `D` in `n` real variables
has at most `(2 * D + 3) ^ n` connected components, in the form of a bound
on any finite family of representatives. -/
theorem poly_components {J : Type} [Fintype J] (P : MvPolynomial J ℝ)
    (s : Finset (J → ℝ)) (hs : ∀ x ∈ s, eval x P ≠ 0)
    (hd : ∀ x ∈ s, ∀ y ∈ s, y ∈ connectedComponentIn {z : J → ℝ | eval z P ≠ 0} x → x = y) :
    s.card ≤ (2 * P.totalDegree + 3) ^ Fintype.card J := by
  let d := 2 * P.totalDegree + 3
  have he : Even (d + 1) := ⟨P.totalDegree + 2, by unfold d; omega⟩
  obtain ⟨Q, hQ, h⟩ := Components.perturbation P s hs d (by unfold d; omega) he
  choose v hmem hmax using fun x : s => h x x.property
  have hinj : Function.Injective v := by
    intro x y hxy
    apply Subtype.ext
    apply hd x x.property y y.property
    rw [connectedComponentIn_eq (hmem x), hxy, ← connectedComponentIn_eq (hmem y)]
    exact mem_connectedComponentIn (hs y y.property)
  rw [← Fintype.card_coe s]
  exact Components.count_maxima d Q hQ v hinj hmax

/-- Strict sign patterns of a finite family of polynomials: count one
representative per pattern, assuming none of the evaluations are zero. -/
theorem poly_strict_signs {J : Type} [Fintype J] {I : Type*} (p : I → MvPolynomial J ℝ)
    (u : Finset I) (s : Finset (J → ℝ)) (hs : ∀ x ∈ s, ∀ i ∈ u, eval x (p i) ≠ 0)
    (hd : ∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ u, 0 < eval x (p i) ↔ 0 < eval y (p i)) → x = y) :
    s.card ≤ (2 * (∑ i ∈ u, (p i).totalDegree) + 3) ^ Fintype.card J := by
  let P := ∏ i ∈ u, p i
  have nz (z : J → ℝ) : eval z P ≠ 0 ↔ ∀ i ∈ u, eval z (p i) ≠ 0 := by
    unfold P
    rw [map_prod, prod_ne_zero_iff]
  have hxP (x : J → ℝ) (hx : x ∈ s) : eval x P ≠ 0 := (nz x).mpr (hs x hx)
  refine (poly_components P s hxP ?_).trans (Nat.pow_le_pow_left ?_ _)
  · intro x hx y hy hxy
    apply hd x hx y hy
    intro i hi
    let A := connectedComponentIn {z | eval z P ≠ 0} x
    have hA : IsPreconnected A := isPreconnected_connectedComponentIn
    have hxA : x ∈ A := mem_connectedComponentIn (hxP x hx)
    have hn : ∀ z ∈ A, eval z (p i) ≠ 0 :=
      fun z hz => (nz z).mp (connectedComponentIn_subset _ _ hz) i hi
    have hc := (p i).continuous_eval.continuousOn (s := A)
    exact ⟨fun h => hA.lt_of_ne hc hn ⟨x, hxA, h⟩ hxy,
      fun h => hA.lt_of_ne hc hn ⟨y, hxy, h⟩ hxA⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (totalDegree_finsetProd u p)) 3

end Erdos1083
