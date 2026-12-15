import Submission.Forms
import Submission.Height

/-! # A bounded detector of nonzero directions

We combine anisotropic integral forms of distinct odd degrees on disjoint blocks.
The highest moving block contributes a nonzero coefficient to the difference of
the two line restrictions. -/

namespace Erdos66

open NumberField
open scoped NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

section Bounds

private def coordBound (x : 𝓞 K) : ℕ :=
  Finset.univ.sup fun i => (zcoord x i).natAbs

private theorem small_coordBound (x : 𝓞 K) : Small (coordBound x) x :=
  fun i => Finset.le_sup (f := fun k => (zcoord x k).natAbs) (Finset.mem_univ i)

private theorem small_sum {ι : Type} [Fintype ι] {b : ι → ℕ} {x : ι → 𝓞 K}
    (hx : ∀ i, Small (b i) (x i)) : Small (∑ i, b i) (∑ i, x i) := by
  intro k
  simp only [zcoord, map_sum, Finsupp.finsetSum_apply]
  exact (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hx i k)

/-- Sum of coordinate bounds for the products of pairs of integer basis vectors. -/
def mulC (K : Type) [Field K] [NumberField K] : ℕ :=
  ∑ i : Idx K, ∑ j : Idx K, coordBound (RingOfIntegers.basis K i * RingOfIntegers.basis K j)

/-- Multiplication in the integral basis is bounded bilinearly. -/
theorem Small.mul {A B : ℕ} {x y : 𝓞 K} (hx : Small A x) (hy : Small B y) :
    Small (mulC K * A * B) (x * y) := by
  let b := RingOfIntegers.basis K
  have hexpand : x * y = ∑ i : Idx K, ∑ j : Idx K,
      zcoord x i • zcoord y j • (b i * b j) := by
    calc
      x * y = (∑ i, zcoord x i • b i) * (∑ j, zcoord y j • b j) :=
        congrArg₂ (· * ·) (b.sum_repr x).symm (b.sum_repr y).symm
      _ = _ := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [hexpand]
  simp only [mulC, Finset.sum_mul]
  refine small_sum fun i => small_sum fun j => ?_
  intro k
  simp only [zcoord, map_smul, Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul]
  exact (Nat.mul_le_mul (hx i) (Nat.mul_le_mul (hy j) (small_coordBound (b i * b j) k))).trans_eq
    (by ac_rfl)

private theorem small_monomial {ι : Type} (s : Finset ι) (c : 𝓞 K) (B : ℕ)
    (x : ι → 𝓞 K) (hx : ∀ i, Small B (x i)) :
    Small (coordBound c * mulC K ^ s.card * B ^ s.card) (c * ∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_coordBound c
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_left_comm c (x i), Finset.card_insert_of_notMem hi,
      pow_succ, pow_succ]
    convert (hx i).mul ih using 1
    ac_rfl

end Bounds

section IntegralForms

variable {ι : Type} [Fintype ι] {j : ℕ}

private def formValue {R : Type} [CommRing R] (c : (Fin j → ι) → R) (x : ι → R) : R :=
  ∑ m : Fin j → ι, c m * ∏ i, x (m i)

private theorem form_bound (c : (Fin j → ι) → 𝓞 K) :
    ∃ D : ℕ, ∀ (B : ℕ) (v : ι → 𝓞 K), (∀ i, Small B (v i)) →
      Small (D * B ^ j) (formValue c v) := by
  refine ⟨∑ m, coordBound (c m) * mulC K ^ j, fun B v hv => ?_⟩
  rw [Finset.sum_mul]
  unfold formValue
  refine small_sum fun m => ?_
  simpa only [Finset.card_univ, Fintype.card_fin] using
    small_monomial Finset.univ (c m) B (fun i => v (m i)) (fun i => hv (m i))

/-- Clear a common denominator in the coefficients of the anisotropic form. -/
private theorem exists_detector_form (K : Type) [Field K] [NumberField K] (j : ℕ) (hj : 0 < j) :
    ∃ c : (Fin j → Fin j × Fin j) → 𝓞 K, ∀ v, formValue c v = 0 → ∀ i, v i = 0 := by
  obtain ⟨a, ha⟩ := exists_form K j hj
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  change ∀ m, ∃ x : 𝓞 K, algebraMap (𝓞 K) K x = (d : 𝓞 K) • a m at hd
  simp_rw [Algebra.smul_def] at hd
  choose c hc using hd
  refine ⟨c, fun v hv i => ?_⟩
  have he := congrArg (algebraMap (𝓞 K) K) hv
  simp only [formValue, map_zero, map_sum, map_mul, map_prod, hc, mul_assoc, ← Finset.mul_sum] at he
  exact (IsFractionRing.to_map_eq_zero_iff (K := K)).mp
    (ha (fun t => algebraMap (𝓞 K) K (v t))
      ((mul_eq_zero.mp he).resolve_left (IsLocalization.map_units K d).ne_zero) i)

end IntegralForms

open Polynomial

section Lines

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {j : ℕ}

private def formLine (c : (Fin j → ι) → R) (A V : ι → R) : R[X] :=
  ∑ m : Fin j → ι, C (c m) * ∏ i, (C (A (m i)) + X * C (V (m i)))

private theorem formLine_eval (c : (Fin j → ι) → R) (A V : ι → R) (r : R) :
    (formLine c A V).eval r = formValue c (fun i => A i + r * V i) := by
  simp only [formLine, formValue, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]

/-- Even when some linear factors have degree zero, their coefficients of `X`
compute the coefficient at the *degree bound* for the product. -/
private theorem formLine_top [Nontrivial R] (c : (Fin j → ι) → R) (A V : ι → R) :
    (formLine c A V).natDegree ≤ j ∧ (formLine c A V).coeff j = formValue c V := by
  have hd (t : ι) : (C (A t) + X * C (V t)).natDegree ≤ 1 := by
    rw [natDegree_C_add]
    exact (natDegree_mul_C_le _ _).trans_eq natDegree_X
  constructor
  · unfold formLine
    refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd (m i))
  · rw [formLine, finsetSum_coeff, formValue]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_C_mul]
    congr 1
    simpa [coeff_add] using coeff_prod_of_natDegree_le Finset.univ
      (fun i => C (A (m i)) + X * C (V (m i))) 1 (fun i _ => hd (m i))

private theorem formValue_neg (hj : Odd j) (c : (Fin j → ι) → R) (V : ι → R) :
    formValue c (-V) = -formValue c V := by
  simp only [formValue, Pi.neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    hj.neg_one_pow, neg_one_mul, mul_neg, Finset.sum_neg_distrib]

end Lines

/-- Restrict a form in `j²` variables by repeating the `h²` coordinates along a
surjection. The difference on a line has top coefficient twice the form on its
direction. Thus if this coefficient vanishes then the direction, and hence the
whole difference, vanishes. -/
private theorem exists_detector_block (K : Type) [Field K] [NumberField K] (h j : ℕ)
    (hh : 0 < h) (hle : h ≤ j) (hj : Odd j) :
    ∃ (D : ℕ) (G : (Fin h × Fin h → 𝓞 K) → 𝓞 K),
      (∀ (B : ℕ) (v : Fin h × Fin h → 𝓞 K), (∀ i, Small B (v i)) →
        Small (D * B ^ j) (G v)) ∧
      ∀ A V : Fin h × Fin h → 𝓞 K, ∃ p : (𝓞 K)[X], p.natDegree ≤ j ∧
        (∀ r, p.eval r = G (fun i => A i + r * V i) - G (fun i => A i - r * V i)) ∧
        (p.coeff j = 0 → p = 0 ∧ ∀ i, V i = 0) := by
  let : NeZero h := ⟨hh.ne'⟩
  let e := (Fin.castLEEmb hle).prodMap (Fin.castLEEmb hle)
  let f := Function.invFun e
  have hf : Function.Surjective f := Function.invFun_surjective e.injective
  obtain ⟨c, hc⟩ := exists_detector_form K j (hh.trans_le hle)
  obtain ⟨D, hD⟩ := form_bound c
  refine ⟨D, fun v => formValue c (v ∘ f),
    fun B v hv => hD B (v ∘ f) (fun i => hv (f i)), ?_⟩
  intro A V
  obtain ⟨hd, hp⟩ := formLine_top c (A ∘ f) (V ∘ f)
  obtain ⟨hd', hq⟩ := formLine_top c (A ∘ f) (-(V ∘ f))
  refine ⟨formLine c (A ∘ f) (V ∘ f) - formLine c (A ∘ f) (-(V ∘ f)),
    (natDegree_sub_le _ _).trans (max_le hd hd'), ?_, ?_⟩
  · intro r
    simp only [eval_sub, formLine_eval, Function.comp_def, Pi.neg_apply, mul_neg, ← sub_eq_add_neg]
  · intro hz
    rw [coeff_sub, hp, hq, formValue_neg hj, sub_neg_eq_add, add_self_eq_zero] at hz
    have hv := hc _ hz
    have hv' : V ∘ f = 0 := funext hv
    refine ⟨by rw [hv', neg_zero, sub_self], fun i => ?_⟩
    obtain ⟨t, rfl⟩ := hf i
    exact hv t

/-- Descend through the blocks: those of larger degree already vanish, and
those of smaller degree cannot affect the coefficient under consideration. -/
private theorem sum_zero_top {R : Type} [CommRing R] {h : ℕ}
    (d : Fin h → ℕ) (hd : StrictMono d) (p : Fin h → R[X])
    (hdeg : ∀ i, (p i).natDegree ≤ d i)
    (htop : ∀ i, (p i).coeff (d i) = 0 → p i = 0)
    (hsum : ∑ i, p i = 0) : ∀ i, (p i).coeff (d i) = 0 := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    calc
      (p i).coeff (d i) = ∑ k, (p k).coeff (d i) := by
        symm
        refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hki => ?_
        rcases lt_or_gt_of_ne hki with hk | hk
        · exact coeff_eq_zero_of_natDegree_lt ((hdeg k).trans_lt (hd hk))
        · rw [htop k (ih k hk), coeff_zero]
      _ = 0 := by rw [← finsetSum_coeff, hsum, coeff_zero]

/-- A polynomially bounded map whose symmetry at `4 * h` distinct parameters
forces the direction of the line to vanish. -/
theorem exists_detector (K : Type) [Field K] [NumberField K] (h : ℕ) (hh : 0 < h) :
    ∃ (C : ℕ) (F : (Fin (h ^ 3) → 𝓞 K) → 𝓞 K),
      (∀ (B : ℕ) (v : Fin (h ^ 3) → 𝓞 K), 1 ≤ B → (∀ i, Small B (v i)) →
        Small (C * B ^ (4 * h)) (F v)) ∧
      ∀ (A V : Fin (h ^ 3) → 𝓞 K) (s : Finset (𝓞 K)), 4 * h ≤ s.card →
        (∀ r ∈ s, F (fun i => A i + r * V i) = F (fun i => A i - r * V i)) →
        ∀ i, V i = 0 := by
  let e : Fin h × Fin h × Fin h ≃ Fin (h ^ 3) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)
  let d (k : Fin h) := 2 * (h + k.val) + 1
  have hmono : StrictMono d := by intro a b hab; unfold d; omega
  have hd (k : Fin h) : d k < 4 * h := by unfold d; omega
  choose D G hG hline using fun k : Fin h =>
    exists_detector_block K h (d k) hh (by unfold d; omega) (odd_two_mul_add_one _)
  refine ⟨∑ k, D k, fun v => ∑ k, G k (fun t => v (e (k, t))), ?_, ?_⟩
  · intro B v hB hv
    rw [Finset.sum_mul]
    refine small_sum fun k i => ?_
    exact (hG k B (fun t => v (e (k, t))) (fun t => hv _) i).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hd k).le))
  · intro A V s hs heq
    choose p hdeg he htop using fun k : Fin h =>
      hline k (fun t => A (e (k, t))) (fun t => V (e (k, t)))
    have hz : ∑ k, p k = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s
      · intro r hr
        simp only [eval_finsetSum, he, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (heq r hr)
      · have hle : (∑ k, p k).natDegree ≤ 4 * h - 1 := by
          refine natDegree_sum_le_of_forall_le _ _ fun k _ => (hdeg k).trans ?_
          have := hd k
          omega
        omega
    have hcoeff := sum_zero_top d hmono p hdeg (fun k hk => (htop k hk).1) hz
    intro i
    obtain ⟨⟨k, t⟩, rfl⟩ := e.surjective i
    exact (htop k (hcoeff k)).2 t

end

end Erdos66
