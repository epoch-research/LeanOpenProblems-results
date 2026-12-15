import Submission.SheetsContinuity

/-!
# Strict sign growth on algebraic sheets

The exponent is the number of base coordinates, not the ambient dimension.
We perturb the sheets to make the fiber equations monic. A single auxiliary
polynomial, positive at all the chosen solutions, encodes the required
nonvanishing and a compact cutoff. We exclude a small positive level of this
polynomial by a determinant on the base. Over each remaining base component
we can then transport all the sampled sign patterns into one finite fiber.
-/

open MvPolynomial Finset Filter Topology

namespace Erdos1083
namespace Sheets

variable {T F I ι : Type} {d : ℕ}

private theorem degree_partial (P : MvPolynomial (Option T) ℝ) :
    (pderiv none P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have h : m + Finsupp.single none 1 ∈ P.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have hdeg := le_totalDegree h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdeg
  exact le_trans (Nat.le_add_right _ _) hdeg

variable [Fintype F] [Fintype I] [Fintype ι]

/-- The square of the product of all test polynomials and all sheet derivatives,
times a cutoff in the fiber variables. Its positive set enforces all three
conditions needed in `transport`. -/
private theorem barrier (P : F → MvPolynomial (Option T) ℝ) (hP : ∀ f, (P f).totalDegree ≤ d)
    (p : I → MvPolynomial F ℝ) (x : ι → T → ℝ) (y : ι → F → ℝ)
    (hreg : ∀ a, Regular P (x a) (y a)) (hp : ∀ a i, eval (y a) (p i) ≠ 0) :
    ∃ H : MvPolynomial (T ⊕ F) ℝ,
      H.totalDegree ≤ 2 * (Fintype.card F * d + ∑ i, (p i).totalDegree) + 2 ∧
      (∀ a, 0 < eval (Sum.elim (x a) (y a)) H) ∧
      ∃ K : Set (F → ℝ), IsCompact K ∧ ∀ z u, 0 < eval (Sum.elim z u) H →
        Regular P z u ∧ (∀ i, eval u (p i) ≠ 0) ∧ u ∈ K := by
  let Q : MvPolynomial (T ⊕ F) ℝ :=
    (∏ f, up f (pderiv none (P f))) * ∏ i, rename Sum.inr (p i)
  have nz (z : T → ℝ) (u : F → ℝ) : eval (Sum.elim z u) Q ≠ 0 ↔
      Regular P z u ∧ ∀ i, eval u (p i) ≠ 0 := by
    simp only [Q, map_mul, map_prod, eval_rename, Sum.elim_comp_inr, eval_up,
      mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const, Regular]
  have hQ : Q.totalDegree ≤ Fintype.card F * d + ∑ i, (p i).totalDegree := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_finsetProd _ _).trans ?_)
      ((totalDegree_finsetProd _ _).trans ?_))
    · rw [← card_univ, ← Nat.nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun f _ =>
        (degree_up _ _).trans ((degree_partial _).trans (hP f))
    · exact sum_le_sum fun i _ => totalDegree_rename_le _ _
  obtain ⟨r, hr⟩ := (Set.finite_range fun a => ∑ f, y a f ^ 2).bddAbove
  obtain ⟨R, hR⟩ := exists_gt r
  let H := Q ^ 2 * (C R - ∑ f : F, X (Sum.inr f) ^ 2)
  let K : Set (F → ℝ) := Set.Icc (fun _ => -Real.sqrt R) (fun _ => Real.sqrt R)
  have formula (z : T → ℝ) (u : F → ℝ) : eval (Sum.elim z u) H =
      (eval (Sum.elim z u) Q) ^ 2 * (R - ∑ f, u f ^ 2) := by
    simp only [H, map_mul, map_pow, map_sub, eval_C, map_sum, eval_X, Sum.elim_inr]
  refine ⟨H, ?_, fun a => ?_, K, isCompact_Icc, fun z u h => ?_⟩
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hQ)) ?_)
    refine (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    exact fun f _ => (totalDegree_X_pow _ _).le
  · rw [formula]
    exact mul_pos (sq_pos_of_ne_zero ((nz _ _).mpr ⟨hreg a, hp a⟩))
      (sub_pos.mpr (lt_of_le_of_lt (hr ⟨a, rfl⟩) hR))
  · rw [formula] at h
    have hsum := lt_of_sub_pos (pos_of_mul_pos_right h (sq_nonneg _))
    have hn := (nz z u).mp ((pow_ne_zero_iff (by decide : 2 ≠ 0)).mp (left_ne_zero_of_mul h.ne'))
    have hf (f : F) : u f ^ 2 ≤ R :=
      (single_le_sum (f := fun f => u f ^ 2) (fun _ _ => sq_nonneg _) (mem_univ f)).trans hsum.le
    exact ⟨hn.1, hn.2, fun f => Real.neg_sqrt_le_of_sq_le (hf f), fun f => Real.le_sqrt_of_sq_le (hf f)⟩

variable [Fintype T]

/-- Use the component bound on one parameter per represented component, then
sum a uniform bound on the number of samples in each component. -/
private theorem count_components (R : MvPolynomial T ℝ) (x : ι → T → ℝ)
    (hx : ∀ i, eval (x i) R ≠ 0) {k : ℕ}
    (h : ∀ (s : Finset ι) (z : T → ℝ),
      (∀ i ∈ s, z ∈ connectedComponentIn {t | eval t R ≠ 0} (x i)) → s.card ≤ k) :
    Fintype.card ι ≤ k * (2 * R.totalDegree + 3) ^ Fintype.card T := by
  classical
  let U := {t | eval t R ≠ 0}
  let L (i : ι) := connectedComponentIn U (x i)
  let S := univ.image L
  have rep (A : S) : ∃ y ∈ U, connectedComponentIn U y = A.val := by
    obtain ⟨i, _, hi⟩ := mem_image.mp A.property
    exact ⟨x i, hx i, hi⟩
  choose v hv he using rep
  have hinj : Function.Injective v := by
    intro A B hab
    apply Subtype.ext
    rw [← he A, hab, he B]
  have hS : S.card ≤ (2 * R.totalDegree + 3) ^ Fintype.card T := by
    rw [← Fintype.card_coe S, ← card_univ, ← card_image_of_injective _ hinj]
    refine poly_components R _ ?_ ?_
    · intro z hz
      obtain ⟨A, _, rfl⟩ := mem_image.mp hz
      exact hv A
    · intro z hz w hw hzw
      obtain ⟨A, _, rfl⟩ := mem_image.mp hz
      obtain ⟨B, _, rfl⟩ := mem_image.mp hw
      exact congrArg v (Subtype.ext ((he A).symm.trans ((connectedComponentIn_eq hzw).trans (he B))))
  rw [← card_univ]
  refine (card_le_mul_card_image_of_maps_to (f := L) (t := S)
    (fun i hi => mem_image_of_mem L hi) k ?_).trans (Nat.mul_le_mul_left k hS)
  intro A hA
  refine h _ (v ⟨A, hA⟩) ?_
  intro i hi
  change _ ∈ L i
  have hmem (B : S) : v B ∈ B.val := by
    rw [← he B]
    exact mem_connectedComponentIn (hv B)
  rw [(mem_filter.mp hi).2]
  exact hmem ⟨A, hA⟩

private theorem same_positive {a b : ℝ} (h : 0 < a * b) : 0 < a ↔ 0 < b :=
  ⟨fun ha => (mul_pos_iff_of_pos_left ha).mp h, fun hb => (mul_pos_iff_of_pos_right hb).mp h⟩

/-- One base polynomial suffices to transport the sign patterns in every component.
At a common base point they give distinct fiber points. -/
private theorem count_samples (hd : 0 < d)
    (P : F → MvPolynomial (Option T) ℝ) (hP : ∀ f, (P f).totalDegree ≤ d)
    (q : F → MvPolynomial (T ⊕ F) ℝ) (hq : ∀ f, (q f).totalDegree < d)
    (heq : ∀ z y, Sol d q z y ↔ OnSheet P z y)
    (p : I → MvPolynomial F ℝ) (x : ι → T → ℝ) (w : ι → F → ℝ)
    (hp : ∀ a i, eval (w a) (p i) ≠ 0)
    (hinj : ∀ a b, (∀ i, 0 < eval (w a) (p i) ↔ 0 < eval (w b) (p i)) → a = b)
    (hsol : ∀ a, ∃ y, OnSheet P (x a) y ∧ Regular P (x a) y ∧ Agree p (w a) y) :
    ∃ R : MvPolynomial T ℝ, R.totalDegree ≤ d ^ Fintype.card F *
        (2 * (Fintype.card F * d + ∑ i, (p i).totalDegree) + 2 + Fintype.card F * d) ∧
      Fintype.card ι ≤ d ^ Fintype.card F * (2 * R.totalDegree + 3) ^ Fintype.card T := by
  choose y hy hyreg hagree using hsol
  have hpy (a : ι) (i : I) : eval (y a) (p i) ≠ 0 := right_ne_zero_of_mul (hagree a i).ne'
  obtain ⟨H, hdeg, hpos, K, hK, hgood⟩ := barrier P hP p x y hyreg hpy
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ a, r < eval (Sum.elim (x a) (y a)) H :=
    eventually_all.mpr fun a => continuousAt_id.eventually_lt continuousAt_const (hpos a)
  obtain ⟨r, hr, hr'⟩ := small_pos hsmall
  obtain ⟨ε, hε, her, R, hR, hx, havoid⟩ := level hd q hq H x hr
  refine ⟨R, hR.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hdeg _)), ?_⟩
  refine count_components R x hx ?_
  intro s z hs
  have lift (a : s) : ∃ u, Sol d q z u ∧ Agree p (w a) u := by
    let U := connectedComponentIn {t | eval t R ≠ 0} (x a)
    have hu : IsPreconnected U := isPreconnected_connectedComponentIn
    have hx₀ : x a ∈ U := mem_connectedComponentIn (hx a)
    have hU (t : T → ℝ) (ht : t ∈ U) (u : F → ℝ) (hu : OnSheet P t u) :
        eval (Sum.elim t u) H ≠ ε :=
      havoid t u ((heq _ _).mpr hu) (connectedComponentIn_subset _ _ ht)
    obtain ⟨u, hsol, _, hsign⟩ := transport P p (w a) (hp a) H ε hK
      (fun t u h => hgood t u (hε.trans h)) hu hU hx₀
      ⟨y a, hy a, her.trans (hr' a), hagree a⟩ (hs a a.property)
    exact ⟨u, (heq _ _).mpr hsol, hsign⟩
  choose v hv hv' using lift
  rw [← Fintype.card_coe s]
  refine fiber_bound q hq z v ?_ hv
  intro a b hab
  refine Subtype.ext (hinj a b fun i => ?_)
  refine (same_positive (hv' a i)).trans ?_
  rw [hab]
  exact (same_positive (hv' b i)).symm

private theorem arithmetic (k b D n L : ℕ) (hL : L ≤ k * (2 * (b + D) + 2 + b)) :
    k * (2 * L + 3) ^ n ≤ (k * (2 * (k * (3 * b + 2)) + 3) ^ n) * (1 + D) ^ n := by
  rw [mul_assoc, ← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have e : (2 * (k * (3 * b + 2)) + 3) * (1 + D) =
      2 * (k * (2 * (b + D) + 2 + b)) + 3 + (6 * k * b + 3) * D := by ring
  rw [e]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hL) 3).trans (Nat.le_add_right _ _)

end Sheets

open Sheets

/-- The number of strict sign patterns on a family of simple real algebraic
sheets grows at most as the sum of the test degrees to the power `card T`.
The constant is uniform in the defining and test polynomials and the samples.
No nonvanishing or simplicity away from the samples is required. -/
theorem sheetBound {T F : Type} [Fintype T] [Fintype F] (B : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} [Fintype I] (p : I → MvPolynomial F ℝ)
      (s : Finset ((T → ℝ) × (F → ℝ))) (P : F → MvPolynomial (Option T) ℝ),
      (∀ f, (P f).totalDegree ≤ B) →
      (∀ z ∈ s, ∀ f, let arg := fun i => Option.elim i (z.2 f) z.1;
        eval arg (P f) = 0 ∧ eval arg (pderiv none (P f)) ≠ 0) →
      (∀ z ∈ s, ∀ i, eval z.2 (p i) ≠ 0) →
      (∀ z ∈ s, ∀ w ∈ s, (∀ i, 0 < eval z.2 (p i) ↔ 0 < eval w.2 (p i)) → z = w) →
      s.card ≤ C * (1 + ∑ i, (p i).totalDegree) ^ Fintype.card T := by
  let d := B + 1
  let k := d ^ Fintype.card F
  let b := Fintype.card F * d
  refine ⟨k * (2 * (k * (3 * b + 2)) + 3) ^ Fintype.card T, ?_, ?_⟩
  · unfold k d
    positivity
  intro I _ p s P hP hs hp hinj
  let x (a : s) := a.val.1
  let w (a : s) := a.val.2
  have hx (a : s) : OnSheet P (x a) (w a) := fun f => (hs a a.property f).1
  have hreg (a : s) : Regular P (x a) (w a) := fun f => (hs a a.property f).2
  have hp' (a : s) (i : I) : eval (w a) (p i) ≠ 0 := hp a a.property i
  have hPd (f : F) : (P f).totalDegree < d := Nat.lt_succ_of_le (hP f)
  obtain ⟨P', hP', q, hq, heq, hsol⟩ := perturb P hPd p x w hx hreg hp'
  obtain ⟨R, hR, hN⟩ := count_samples (Nat.succ_pos B) P' hP' q hq heq p x w hp'
    (fun a b h => Subtype.ext (hinj a a.property b b.property h)) hsol
  rw [← Fintype.card_coe s]
  exact hN.trans (arithmetic k b _ _ R.totalDegree hR)

end Erdos1083
