import FormalConjecturesUtil

/-! # A large-squares inequality for primitive Dirichlet characters

The rows have levels `1 ≤ q ≤ Q`. Distinct rows are orthogonal on a full
period of length `q * q'`. A remaining partial period costs at most `Q ^ 2`
per off-diagonal Gram entry; there are at most `Q ^ 2` rows.
-/

namespace BVChars30

open Finset
open scoped BigOperators ComplexConjugate

/-- A row is indexed by its level minus one, and a primitive character of that level. -/
abbrev Row (Q : ℕ) := Σ i : Fin Q, {χ : DirichletCharacter ℂ (i.val + 1) // χ.IsPrimitive}

noncomputable instance primitiveFintype (q : ℕ) :
    Fintype {χ : DirichletCharacter ℂ q // χ.IsPrimitive} := Fintype.ofFinite _

/-- Evaluation on naturals, with the character zero-extended on nonunits as usual. -/
noncomputable def eval {Q : ℕ} (r : Row Q) (n : ℕ) : ℂ := r.2.val (n : ZMod (r.1.val + 1))

/-- There are at most `Q ^ 2` primitive character rows of levels up to `Q`. -/
theorem card_row_le (Q : ℕ) : Fintype.card (Row Q) ≤ Q ^ 2 := by
  classical
  unfold Row
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin Q, Q := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ Fintype.card (DirichletCharacter ℂ (i.val + 1)) := Fintype.card_subtype_le _
        _ = (i.val + 1).totient := by
          rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
        _ ≤ i.val + 1 := Nat.totient_le _
        _ ≤ Q := i.isLt
    _ = Q ^ 2 := by simp [pow_two]

/-- A complete shifted period of a nonprincipal character sums to zero. -/
theorem sum_period_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (b : ZMod q) : ∑ k ∈ range q, χ (b + k) = 0 := by
  calc
    _ = ∑ k : Fin q, χ (b + (k.val : ZMod q)) := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ x : ZMod q, χ (b + x) := by
      refine Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ fun k ↦ ?_
      cases q with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ q =>
        exact congrArg (fun x : ZMod (q + 1) ↦ χ (b + x)) (ZMod.natCast_zmod_val (n := q + 1) k)
    _ = ∑ x : ZMod q, χ x := Equiv.sum_comp (Equiv.addLeft b) χ
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

private lemma norm_sum_range_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (b : ZMod q) (m : ℕ) : ‖∑ k ∈ range m, χ (b + k)‖ ≤ (q : ℝ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < q
    · calc
        _ ≤ ∑ k ∈ range m, ‖χ (b + k)‖ := norm_sum_le ..
        _ ≤ ∑ _ ∈ range m, (1 : ℝ) := sum_le_sum fun _ _ ↦ χ.norm_le_one _
        _ = (m : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast hm.le
    · have hdecomp : m - q + q = m := Nat.sub_add_cancel (by omega)
      have htail : ∑ k ∈ range q, χ (b + ((m - q + k : ℕ) : ZMod q)) = 0 := by
        simpa only [Nat.cast_add, add_assoc] using sum_period_eq_zero χ hχ (b + (m - q : ℕ))
      rw [← hdecomp, sum_range_add, htail, add_zero]
      exact ih (m - q) (Nat.sub_lt (by have := NeZero.pos q; omega) (NeZero.pos q))

/-- The incomplete character sum bound holds for every nonprincipal character. -/
theorem nonprincipal_interval_Ioc (A B : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) : ‖∑ n ∈ Ioc A B, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  simpa only [Nat.cast_add] using norm_sum_range_le χ hχ ((A + 1 : ℕ) : ZMod q) (B + 1 - (A + 1))

/-- The one-character bound, in endpoint form on `(A, B]`. -/
theorem primitive_interval_Ioc (A B : ℕ) {q : ℕ} (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : ‖∑ n ∈ Ioc A B, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  apply nonprincipal_interval_Ioc A B χ
  intro h
  have hc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h
  rw [show χ.conductor = q from hχ] at hc
  omega

/-- The one-character bound on the `M` integers after `A`. -/
theorem primitive_interval (A M : ℕ) {q : ℕ} (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : ‖∑ n ∈ Ioc A (A + M), χ (n : ZMod q)‖ ≤ (q : ℝ) :=
  primitive_interval_Ioc A (A + M) hq χ hχ

open DirichletCharacter in
private noncomputable def pairChar {p q : ℕ} (χ : DirichletCharacter ℂ p)
    (ψ : DirichletCharacter ℂ q) : DirichletCharacter ℂ (p * q) :=
  changeLevel (dvd_mul_right p q) χ / changeLevel (dvd_mul_left q p) ψ

private lemma lift_nat {p d n : ℕ} (hd : p ∣ d) (χ : DirichletCharacter ℂ p)
    (hn : n.Coprime d) : DirichletCharacter.changeLevel hd χ (n : ZMod d) = χ (n : ZMod p) := by
  simpa only [Int.cast_natCast] using
    χ.changeLevel_eq_cast_of_dvd' hd (a := (n : ℤ)) (Nat.isCoprime_iff_coprime.mpr hn)

/-- On units both lifts evaluate as the originals. On a nonunit modulo `p * q`,
at least one of the original values is zero as well. -/
private lemma pairChar_apply {p q : ℕ} (χ : DirichletCharacter ℂ p) (ψ : DirichletCharacter ℂ q)
    (n : ℕ) : pairChar χ ψ (n : ZMod (p * q)) = χ (n : ZMod p) * conj (ψ (n : ZMod q)) := by
  by_cases hn : n.Coprime (p * q)
  · simp only [pairChar, div_eq_mul_inv, MulChar.mul_apply, ← MulChar.star_apply', lift_nat _ _ hn]
    rfl
  · rw [(pairChar χ ψ).map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr hn)]
    by_cases hp : n.Coprime p
    · have hq : ¬ n.Coprime q := fun h ↦ hn (Nat.coprime_mul_iff_right.mpr ⟨hp, h⟩)
      simp [ψ.map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr hq)]
    · simp [χ.map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr hp)]

/-- Equal lifts of primitive characters have the same conductor and hence the
same original level. At that level `changeLevel` is injective. -/
private lemma pair_ne_one {Q : ℕ} {r s : Row Q} (hne : r ≠ s) : pairChar r.2.val s.2.val ≠ 1 := by
  obtain ⟨i, χ⟩ := r
  obtain ⟨j, ψ⟩ := s
  intro he
  have heq := div_eq_one.mp he
  have hc := congrArg DirichletCharacter.conductor heq
  simp only [DirichletCharacter.conductor_changeLevel] at hc
  change χ.val.conductor = ψ.val.conductor at hc
  rw [show χ.val.conductor = i.val + 1 from χ.property,
    show ψ.val.conductor = j.val + 1 from ψ.property] at hc
  have hij : i = j := Fin.ext (by omega)
  subst j
  have hχψ : χ = ψ := Subtype.ext (DirichletCharacter.changeLevel_injective _ heq)
  exact hne (hχψ ▸ rfl)

/-- The two distinct rows are exactly orthogonal on a shifted product period. -/
theorem pair_period_eq_zero {Q : ℕ} {r s : Row Q} (hne : r ≠ s) (b : ℕ) :
    ∑ n ∈ range ((r.1.val + 1) * (s.1.val + 1)), eval r (b + n) * conj (eval s (b + n)) = 0 := by
  simp only [eval, ← pairChar_apply]
  simp only [Nat.cast_add]
  exact sum_period_eq_zero _ (pair_ne_one hne) _

/-- Only an incomplete period can contribute to an off-diagonal Gram entry. -/
theorem gram_offdiag_le {Q : ℕ} (A B : ℕ) {r s : Row Q} (hne : r ≠ s) :
    ‖∑ n ∈ Ioc A B, eval r n * conj (eval s n)‖ ≤ (Q : ℝ) ^ 2 := by
  simp only [eval, ← pairChar_apply]
  calc
    _ ≤ (((r.1.val + 1) * (s.1.val + 1) : ℕ) : ℝ) :=
      nonprincipal_interval_Ioc A B _ (pair_ne_one hne)
    _ ≤ (Q : ℝ) ^ 2 := by
      rw [pow_two]
      exact_mod_cast Nat.mul_le_mul r.1.isLt s.1.isLt

/-- The diagonal is bounded by the interval length, also for reversed endpoints. -/
theorem gram_diag_le {Q : ℕ} (A B : ℕ) (r : Row Q) :
    ‖∑ n ∈ Ioc A B, eval r n * conj (eval r n)‖ ≤ ((B - A : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Ioc A B, ‖eval r n * conj (eval r n)‖ := norm_sum_le ..
    _ ≤ ∑ _ ∈ Ioc A B, (1 : ℝ) := by
      apply sum_le_sum
      intro n _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (r.2.val.norm_le_one _) (norm_nonneg _) (r.2.val.norm_le_one _)
    _ = _ := by simp

section Gram

variable {ι ν : Type*} [Fintype ι] (t : Finset ν) (u : ι → ν → ℂ)

/-- Expansion of the squared norm of a linear combination of rows. -/
private lemma gram_expansion (c : ι → ℂ) :
    ((∑ n ∈ t, ‖∑ i, c i * u i n‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, c i * conj (c j) * (∑ n ∈ t, u i n * conj (u j n)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum,
    map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ ↦ by ring

private lemma dual_gram_bound (c : ι → ℂ) (D K : ℝ) (hK : 0 ≤ K)
    (hd : ∀ i, ‖∑ n ∈ t, u i n * conj (u i n)‖ ≤ D)
    (ho : ∀ i j, i ≠ j → ‖∑ n ∈ t, u i n * conj (u j n)‖ ≤ K) :
    (∑ n ∈ t, ‖∑ i, c i * u i n‖ ^ 2) ≤ (D + (Fintype.card ι : ℝ) * K) * ∑ i, ‖c i‖ ^ 2 := by
  classical
  let G (i j : ι) := ∑ n ∈ t, u i n * conj (u j n)
  have term (i j : ι) : ‖c i * conj (c j) * G i j‖ ≤
      (if j = i then D * ‖c i‖ ^ 2 else 0) + (‖c i‖ * ‖c j‖) * K := by
    simp only [norm_mul, Complex.norm_conj]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      calc
        _ ≤ ‖c i‖ * ‖c i‖ * D := mul_le_mul_of_nonneg_left (hd i) (by positivity)
        _ ≤ _ := by rw [pow_two, mul_comm D]; exact le_add_of_nonneg_right (by positivity)
    · simpa only [if_neg h, zero_add] using
        mul_le_mul_of_nonneg_left (ho i j (Ne.symm h)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum : 0 ≤ ∑ n ∈ t, ‖∑ i, c i * u i n‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    _ = ‖((∑ n ∈ t, ‖∑ i, c i * u i n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum]
    _ = ‖∑ i, ∑ j, c i * conj (c j) * G i j‖ := by rw [gram_expansion]
    _ ≤ ∑ i, ‖∑ j, c i * conj (c j) * G i j‖ := norm_sum_le ..
    _ ≤ ∑ i, ∑ j, ‖c i * conj (c j) * G i j‖ := sum_le_sum fun _ _ ↦ norm_sum_le ..
    _ ≤ ∑ i, ∑ j, ((if j = i then D * ‖c i‖ ^ 2 else 0) + (‖c i‖ * ‖c j‖) * K) :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ term i j
    _ = D * (∑ i, ‖c i‖ ^ 2) + (∑ i, ‖c i‖) ^ 2 * K := by
      simp [sum_add_distrib, ← sum_mul, ← mul_sum, pow_two]
    _ ≤ D * (∑ i, ‖c i‖ ^ 2) + ((Fintype.card ι : ℝ) * ∑ i, ‖c i‖ ^ 2) * K := by
      gcongr
      simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ ‖c i‖))
    _ = _ := by ring

/-- A finite Gram bound in coefficient form. `D` controls the diagonal and `K`
each off-diagonal entry. There are no assumptions on the complex coefficients. -/
theorem large_squares_of_gram (a : ν → ℂ) (D K : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hd : ∀ i, ‖∑ n ∈ t, u i n * conj (u i n)‖ ≤ D)
    (ho : ∀ i j, i ≠ j → ‖∑ n ∈ t, u i n * conj (u j n)‖ ≤ K) :
    (∑ i, ‖∑ n ∈ t, a n * u i n‖ ^ 2) ≤ (D + (Fintype.card ι : ℝ) * K) * ∑ n ∈ t, ‖a n‖ ^ 2 := by
  let b (i : ι) := ∑ n ∈ t, a n * u i n
  let E : ℝ := ∑ i, ‖b i‖ ^ 2
  let v (n : ν) := ∑ i, conj (b i) * u i n
  change E ≤ _
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hz : E = 0
  · rw [hz]; positivity
  have hpair : (E : ℂ) = ∑ n ∈ t, a n * v n := by
    calc
      _ = ∑ i, conj (b i) * b i := by
        simp only [E, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul']
      _ = _ := by
        change (∑ i, conj (b i) * (∑ n ∈ t, a n * u i n)) = ∑ n ∈ t, a n * ∑ i, conj (b i) * u i n
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun n _ ↦ sum_congr rfl fun i _ ↦ by ring
  have hlin : E ≤ ∑ n ∈ t, ‖a n‖ * ‖v n‖ := calc
    _ = ‖(E : ℂ)‖ := by simp [abs_of_nonneg hE]
    _ = ‖∑ n ∈ t, a n * v n‖ := by rw [hpair]
    _ ≤ _ := by simpa only [norm_mul] using norm_sum_le t (fun n ↦ a n * v n)
  have hv : (∑ n ∈ t, ‖v n‖ ^ 2) ≤ (D + (Fintype.card ι : ℝ) * K) * E := by
    simpa only [v, E, Complex.norm_conj] using dual_gram_bound t u (fun i ↦ conj (b i)) D K hK hd ho
  refine le_of_mul_le_mul_right (a := E) ?_ (lt_of_le_of_ne hE (Ne.symm hz))
  calc
    E * E = E ^ 2 := (pow_two _).symm
    _ ≤ (∑ n ∈ t, ‖a n‖ * ‖v n‖) ^ 2 := pow_le_pow_left₀ hE hlin _
    _ ≤ (∑ n ∈ t, ‖a n‖ ^ 2) * ∑ n ∈ t, ‖v n‖ ^ 2 := sum_mul_sq_le_sq_mul_sq ..
    _ ≤ (∑ n ∈ t, ‖a n‖ ^ 2) * ((D + (Fintype.card ι : ℝ) * K) * E) := by gcongr
    _ = _ := by ring

end Gram

/-- The large-squares estimate on `(A, B]`. The length is the natural subtraction
`B - A`, so no ordering assumption on the endpoints is needed. -/
theorem large_squares_Ioc (Q A B : ℕ) (a : ℕ → ℂ) :
    (∑ r : Row Q, ‖∑ n ∈ Ioc A B, a n * eval r n‖ ^ 2) ≤
      (((B - A : ℕ) : ℝ) + (Q : ℝ) ^ 4) * ∑ n ∈ Ioc A B, ‖a n‖ ^ 2 := by
  have h := large_squares_of_gram (Ioc A B) (eval (Q := Q)) a ((B - A : ℕ) : ℝ) ((Q : ℝ) ^ 2)
    (by positivity) (sq_nonneg _) (gram_diag_le A B) (fun _ _ ↦ gram_offdiag_le A B)
  have hcard : (Fintype.card (Row Q) : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast card_row_le Q
  refine h.trans ?_
  calc
    _ ≤ (((B - A : ℕ) : ℝ) + (Q : ℝ) ^ 2 * Q ^ 2) * ∑ n ∈ Ioc A B, ‖a n‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- For any complex coefficients, the sum of squared primitive character sums
on `A + 1, …, A + M` is bounded by `(M + Q ^ 4)` times the coefficient energy. -/
theorem large_squares (Q A M : ℕ) (a : ℕ → ℂ) :
    (∑ r : Row Q, ‖∑ n ∈ Ioc A (A + M), a n * eval r n‖ ^ 2) ≤
      ((M : ℝ) + (Q : ℝ) ^ 4) * ∑ n ∈ Ioc A (A + M), ‖a n‖ ^ 2 := by
  simpa only [Nat.add_sub_cancel_left] using large_squares_Ioc Q A (A + M) a

end BVChars30

