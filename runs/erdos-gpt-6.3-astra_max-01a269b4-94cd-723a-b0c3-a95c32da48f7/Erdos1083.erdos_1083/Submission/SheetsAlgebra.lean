import Submission.Components

/-!
# A finite algebra over the parameter space

We use equations `u f ^ d = q f (x, u)` of lower total degree on the right.
Modulo these equations all polynomials are spanned, over the polynomials in
`x`, by the monomials in `u` of individual degree less than `d`. Only the
spanning property on solutions is needed. It gives both a bound on the size
of a fiber and a small matrix for multiplication by a polynomial.
-/

open MvPolynomial Finset

namespace Erdos1083.Sheets

variable {T F ι : Type} {d : ℕ}

/-- The polynomial equations defining the fibers. -/
def Sol (d : ℕ) (q : F → MvPolynomial (T ⊕ F) ℝ) (x : T → ℝ) (y : F → ℝ) : Prop :=
  ∀ f, y f ^ d = eval (Sum.elim x y) (q f)

variable [Fintype T] [Fintype F]

private noncomputable def val (e : F → Fin d) (y : F → ℝ) : ℝ :=
  ∏ f, y f ^ (e f).val

/-- Reduction does not increase total degree, even counting the parameter variables. -/
private theorem reduce [DecidableEq F] (q : F → MvPolynomial (T ⊕ F) ℝ)
    (hq : ∀ f, (q f).totalDegree < d) (p : MvPolynomial (T ⊕ F) ℝ) :
    ∃ a : (F → Fin d) → MvPolynomial T ℝ,
      (∀ e, (a e).totalDegree ≤ p.totalDegree) ∧ ∀ x y, Sol d q x y →
      eval (Sum.elim x y) p = ∑ e, eval x (a e) * val e y := by
  classical
  induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have term (m : (T ⊕ F) →₀ ℕ) (hm : m ∈ p.support) :
        ∃ a : (F → Fin d) → MvPolynomial T ℝ,
          (∀ e, (a e).totalDegree ≤ n) ∧ ∀ x y, Sol d q x y →
          eval (Sum.elim x y) (monomial m (coeff m p)) = ∑ e, eval x (a e) * val e y := by
      have hle := (le_totalDegree hm).trans_eq hn
      by_cases small : ∀ f, m (Sum.inr f) < d
      · let e : F → Fin d := fun f => ⟨_, small f⟩
        let b : MvPolynomial T ℝ := C (coeff m p) * ∏ t, X t ^ m (Sum.inl t)
        refine ⟨fun i => if i = e then b else 0, fun i => ?_, fun x y _ => ?_⟩
        · dsimp only
          split
          · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at hle
            refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]
            refine (totalDegree_finsetProd _ _).trans ?_
            simp_rw [totalDegree_X_pow]
            exact (Nat.le_add_right _ _).trans hle
          · simp
        · rw [Fintype.sum_eq_single e]
          · dsimp only
            rw [if_pos rfl, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fintype.prod_sum_type, ← mul_assoc]
            simp only [b, map_mul, map_prod, eval_C, map_pow, eval_X, val, e,
              Sum.elim_inl, Sum.elim_inr]
          · intro i hi
            simp [hi]
      · push Not at small
        obtain ⟨f, hf⟩ := small
        obtain ⟨r, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hf)
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at hle
        let c := coeff (Finsupp.single (Sum.inr f) d + r) p
        have hlt : (q f * monomial r c).totalDegree < n := by
          refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
          exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (hq f) (totalDegree_monomial_le _ _)) hle
        obtain ⟨a, ha, ha'⟩ := ih _ hlt _ rfl
        refine ⟨a, fun e => (ha e).trans hlt.le, fun x y hs => ?_⟩
        rw [monomial_single_add, map_mul, map_pow, eval_X, Sum.elim_inr, hs f,
          ← map_mul, ha' x y hs]
    choose a ha ha' using fun m : p.support => term m m.property
    refine ⟨fun e => ∑ m : p.support, a m e,
      fun e => totalDegree_finsetSum_le fun m _ => ha m e, fun x y hs => ?_⟩
    calc
      eval (Sum.elim x y) p =
          ∑ m : p.support, eval (Sum.elim x y) (monomial m.val (coeff m p)) := by
            rw [sum_coe_sort p.support (fun m => eval _ (monomial m (coeff m p))), ← map_sum]
            exact congrArg _ p.as_sum
      _ = _ := by
        simp only [ha' _ x y hs, map_sum, sum_mul]
        rw [sum_comm]

omit [Fintype F] in
/-- Arbitrary functions on a finite family of distinct points interpolate. -/
private theorem interpolate [Fintype ι] (v : ι → F → ℝ) (hv : Function.Injective v)
    (g : ι → ℝ) : ∃ p : MvPolynomial F ℝ, ∀ a, eval (v a) p = g a := by
  classical
  have sep (a b : ι) : ∃ p : MvPolynomial F ℝ,
      eval (v a) p = 1 ∧ (a ≠ b → eval (v b) p = 0) := by
    by_cases hab : a = b
    · exact ⟨1, map_one _, fun h => (h hab).elim⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv.ne hab)
    refine ⟨C ((v a j - v b j)⁻¹) * (X j - C (v b j)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hj]
    · simp
  choose p hp hp' using sep
  refine ⟨∑ a, C (g a) * ∏ b, p a b, fun b => ?_⟩
  simp only [map_sum, map_mul, map_prod, eval_C]
  rw [Fintype.sum_eq_single b]
  · simp [hp]
  · intro a hab
    rw [prod_eq_zero (mem_univ b) (hp' a b hab), mul_zero]

/-- A fiber contains at most `d ^ card F` points, by interpolation and reduction. -/
theorem fiber_bound [Fintype ι] (q : F → MvPolynomial (T ⊕ F) ℝ)
    (hq : ∀ f, (q f).totalDegree < d) (x : T → ℝ) (v : ι → F → ℝ)
    (hv : Function.Injective v) (hs : ∀ a, Sol d q x (v a)) :
    Fintype.card ι ≤ d ^ Fintype.card F := by
  classical
  let g (e : F → Fin d) (i : ι) := val e (v i)
  let S := Submodule.span ℝ (Set.range g)
  have htop : S = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro w
    obtain ⟨p, hp⟩ := interpolate v hv w
    obtain ⟨a, _, ha⟩ := reduce q hq (rename Sum.inr p)
    have hw : w = ∑ e, eval x (a e) • g e := by
      funext i
      have h := ha x (v i) (hs i)
      rw [eval_rename, Sum.elim_comp_inr, hp] at h
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g] using h
    rw [hw]
    exact S.sum_mem fun e _ => S.smul_mem _ (Submodule.subset_span ⟨e, rfl⟩)
  have hdim : Module.finrank ℝ S ≤ Fintype.card (F → Fin d) := finrank_range_le_card g
  rwa [htop, finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] at hdim

variable {κ : Type}

private theorem sum_degree_le [Fintype κ] (b : κ → ℕ) {D : ℕ} (hb : ∀ i, b i ≤ D) :
    ∑ i, b i ≤ Fintype.card κ * D := by
  simpa only [Finset.card_univ, Nat.nsmul_eq_mul] using
    sum_le_card_nsmul univ b D (fun i _ => hb i)

omit [Fintype T] in
private theorem det_degree [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (MvPolynomial T ℝ))
    {D : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card κ * D := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  exact (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans
    (sum_degree_le _ fun i => hM (σ i) i))

omit [Fintype T] in
/-- Pick a small positive level outside the spectra of the sampled matrices.
A single determinant rules out this eigenvalue on its nonvanishing set. -/
private theorem matrix_level [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (MvPolynomial T ℝ)) {D : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D)
    (x : ι → T → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ∃ R : MvPolynomial T ℝ,
      R.totalDegree ≤ Fintype.card κ * D ∧ (∀ i, eval (x i) R ≠ 0) ∧
      ∀ z (v : κ → ℝ), eval z R ≠ 0 → v ≠ 0 →
        ¬ (∀ e, ε * v e = ∑ i, eval z (M e i) * v i) := by
  let A (z : T → ℝ) := (eval z).mapMatrix M
  let bad := ⋃ i, {ε : ℝ | (A (x i)).charpoly.IsRoot ε}
  have hbad : bad.Finite := Set.finite_iUnion fun i =>
    Polynomial.finite_setOfPred_isRoot (A (x i)).charpoly_monic.ne_zero
  obtain ⟨ε, hε, hε'⟩ := Set.not_subset.mp
    (show ¬ Set.Ioo 0 r ⊆ bad from fun h => Set.Ioo_infinite hr (hbad.subset h))
  let N := Matrix.scalar κ (C ε) - M
  have hev (z : T → ℝ) : eval z N.det = (Matrix.scalar κ ε - A z).det := by
    unfold N A
    rw [RingHom.map_det, map_sub, Matrix.scalar_apply, Matrix.scalar_apply,
      RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero (eval z))]
    simp only [eval_C]
  refine ⟨ε, hε.1, hε.2, N.det, det_degree N ?_, fun i => ?_, fun z v hz hv he => ?_⟩
  · intro i j
    rw [show N i j = Matrix.scalar κ (C ε) i j - M i j from rfl]
    refine (totalDegree_sub _ _).trans (max_le ?_ (hM i j))
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split <;> simp
  · rw [hev, ← Matrix.eval_charpoly]
    exact fun h => hε' (Set.mem_iUnion.mpr ⟨i, h⟩)
  · rw [hev] at hz
    apply hz
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply]
    funext e
    rw [Matrix.mulVec_diagonal]
    exact he e

/-- For any polynomial `H`, there is a small positive level avoiding all its
values on the sampled fibers. A base polynomial of controlled degree certifies
avoidance on an open set containing all the samples. -/
theorem level [Fintype ι] (hd : 0 < d) (q : F → MvPolynomial (T ⊕ F) ℝ)
    (hq : ∀ f, (q f).totalDegree < d) (H : MvPolynomial (T ⊕ F) ℝ)
    (x : ι → T → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ∃ R : MvPolynomial T ℝ,
      R.totalDegree ≤ d ^ Fintype.card F * (H.totalDegree + Fintype.card F * d) ∧
      (∀ i, eval (x i) R ≠ 0) ∧
      ∀ z y, Sol d q z y → eval z R ≠ 0 → eval (Sum.elim z y) H ≠ ε := by
  classical
  let Y (e : F → Fin d) : MvPolynomial (T ⊕ F) ℝ := ∏ f, X (Sum.inr f) ^ (e f).val
  have deg (e : F → Fin d) : (Y e).totalDegree ≤ Fintype.card F * d := by
    refine (totalDegree_finsetProd _ _).trans (sum_degree_le _ fun f => ?_)
    rw [totalDegree_X_pow]
    exact (e f).isLt.le
  choose a ha he using fun e => reduce q hq (H * Y e)
  let M := Matrix.of a
  have hM (e i : F → Fin d) :
      (M e i).totalDegree ≤ H.totalDegree + Fintype.card F * d :=
    (ha e i).trans ((totalDegree_mul H _).trans (Nat.add_le_add_left (deg e) _))
  obtain ⟨ε, hε, hε', R, hR, hx, h⟩ := matrix_level M hM x hr
  rw [Fintype.card_fun, Fintype.card_fin] at hR
  refine ⟨ε, hε, hε', R, hR, hx, fun z y hs hz heq => ?_⟩
  let v (e : F → Fin d) := val e y
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 (fun _ => ⟨0, hd⟩)
    simp [v, val] at this
  apply h z v hz hv
  intro e
  have hY : eval (Sum.elim z y) (Y e) = v e := by
    simp only [Y, map_prod, map_pow, eval_X, Sum.elim_inr, v, val]
  have hh := he e z y hs
  rw [map_mul, heq, hY] at hh
  exact hh

end Erdos1083.Sheets
