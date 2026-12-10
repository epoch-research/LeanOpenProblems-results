import Mathlib

/-!
# Sign tests on real radical towers

Append coordinates successively by taking the real square root or the inverse of a
polynomial in the coordinates so far. A polynomial sign on the resulting graph is
decoded from polynomial signs on the original base. This includes mathlib's total
operations: a nonpositive radicand and a zero denominator both give coordinate zero.

* `SignRadical.Tower.encode` handles a finite family of polynomials in all tower coordinates.
* `SignRadical.Tower.encode_readout` handles ambient tests after polynomial readouts of the
  tower (in particular, rational expressions once their inverses have been adjoined).

If the height is `n` and every operation argument has total degree at most `d`, each
original polynomial `p` costs at most `(10 * (1+d))^n * (1+p.totalDegree)` on the base.
-/

noncomputable section

open MvPolynomial Finset SignType
open scoped BigOperators

namespace SignRadical

variable {σ : Type*}

/-- Multivariate polynomial with arbitrary real coefficients. -/
abbrev RPoly (σ : Type*) := MvPolynomial σ ℝ

/-- Extend a point by one scalar in the `none` coordinate. -/
def extend (x : σ → ℝ) (z : ℝ) : Option σ → ℝ := fun j => j.elim z x

private abbrev coef (p : RPoly (Option σ)) (k : ℕ) : RPoly σ :=
  (optionEquivLeft ℝ σ p).coeff k

private theorem eval_expand (x : σ → ℝ) (z : ℝ) (p : RPoly (Option σ))
    {m : ℕ} (hm : p.totalDegree < m) :
    eval (extend x z) p = ∑ k ∈ range m, eval x (coef p k) * z ^ k := by
  unfold extend
  rw [optionEquivLeft_elim_eval, Polynomial.eval_map]
  apply Polynomial.eval₂_eq_sum_range'
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree _ _).trans_lt hm

private theorem eval_extend_zero (x : σ → ℝ) (p : RPoly (Option σ)) :
    eval (extend x 0) p = eval x (coef p 0) := by
  unfold extend
  rw [optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_at_zero]

private lemma sum_pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range (2 * m), f k = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- `r = 0, 1` give the even and odd coefficients after reducing modulo `Z² − D`. -/
private def part (D : RPoly σ) (p : RPoly (Option σ)) (r : ℕ) : RPoly σ :=
  ∑ i ∈ range (p.totalDegree + 1), coef p (2 * i + r) * D ^ i

private theorem eval_parts (x : σ → ℝ) (z : ℝ) (D : RPoly σ) (p : RPoly (Option σ))
    (hz : z ^ 2 = eval x D) :
    eval (extend x z) p = eval x (part D p 0) + eval x (part D p 1) * z := by
  rw [eval_expand x z p (m := 2 * (p.totalDegree + 1)) (by omega), sum_pairs]
  simp only [part, map_sum, map_mul, map_pow, Nat.add_zero, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_succ, pow_mul, hz, mul_assoc]

private theorem degree_part (D : RPoly σ) (p : RPoly (Option σ)) (r : ℕ) :
    (part D p r).totalDegree ≤ p.totalDegree + p.totalDegree * D.totalDegree := by
  apply (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i hi
  have h : i ≤ p.totalDegree := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (totalDegree_mul _ _).trans <| Nat.add_le_add
    (totalDegree_coeff_optionEquivLeft_le ℝ σ _ _) <|
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ h)

/-- Clear the denominator by the *even* power `D^(2d)`, positive whenever `D ≠ 0`. -/
private def cleared (D : RPoly σ) (p : RPoly (Option σ)) : RPoly σ :=
  ∑ i ∈ range (p.totalDegree + 1), coef p i * D ^ (2 * p.totalDegree - i)

private theorem eval_cleared (x : σ → ℝ) (D : RPoly σ) (p : RPoly (Option σ)) (hD : eval x D ≠ 0) :
    eval x (cleared D p) = eval (extend x (eval x D)⁻¹) p * eval x D ^ (2 * p.totalDegree) := by
  rw [eval_expand x _ p (Nat.lt_succ_self p.totalDegree)]
  simp only [cleared, map_sum, map_mul, map_pow, sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [pow_sub₀ _ hD (by omega : i ≤ 2 * p.totalDegree), inv_pow]
  ring

private theorem degree_cleared (D : RPoly σ) (p : RPoly (Option σ)) :
    (cleared D p).totalDegree ≤ p.totalDegree + 2 * p.totalDegree * D.totalDegree := by
  apply (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i _
  exact (totalDegree_mul _ _).trans <| Nat.add_le_add
    (totalDegree_coeff_optionEquivLeft_le ℝ σ _ _) <|
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private def addDecode (a b norm : SignType) : SignType :=
  if a = 0 then b else if a = b then a else norm * a

private theorem addDecode_correct (a b : ℝ) :
    addDecode (sign a) (sign b) (sign (a ^ 2 - b ^ 2)) = sign (a + b) := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, sign_mul]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [addDecode, *, add_neg, add_pos]
  · simp [sign_neg (by linarith : a - b < 0)]
  · simp [sign_pos (by linarith : 0 < a - b)]

/-- Allowed operations at one level. -/
inductive Op where
  | sqrt
  | inv
  deriving DecidableEq

namespace Op

/-- The value of the new scalar coordinate. -/
def value : Op → ℝ → ℝ
  | .sqrt => Real.sqrt
  | .inv => (·⁻¹)

/-- Five lower-level tests suffice for either operation. Slots 0 and 1 hold the
argument `D` and the constant coefficient `p|_{Z=0}`, respectively. -/
def tests (op : Op) (D : RPoly σ) (p : RPoly (Option σ)) : Fin 5 → RPoly σ :=
  match op with
  | .sqrt =>
    let A := part D p 0
    let B := part D p 1
    ![D, coef p 0, A, B, A ^ 2 - B ^ 2 * D]
  | .inv => ![D, coef p 0, cleared D p, 0, 0]

/-- Ternary sign decoder for a single level. -/
def decode : Op → (Fin 5 → SignType) → SignType
  | .sqrt, s => if s 0 = 1 then addDecode (s 2) (s 3) (s 4) else s 1
  | .inv, s => if s 0 = 0 then s 1 else s 2

/-- One-step sign elimination, including the zero-coordinate branches. -/
theorem decode_tests (op : Op) (D : RPoly σ) (p : RPoly (Option σ)) (x : σ → ℝ) :
    op.decode (fun j => sign (eval x (op.tests D p j))) =
      sign (eval (extend x (op.value (eval x D))) p) := by
  cases op with
  | sqrt =>
    let A := part D p 0
    let B := part D p 1
    change (if sign (eval x D) = 1 then addDecode (sign (eval x A)) (sign (eval x B))
      (sign (eval x (A ^ 2 - B ^ 2 * D))) else sign (eval x (coef p 0))) =
      sign (eval (extend x (Real.sqrt (eval x D))) p)
    by_cases h : 0 < eval x D
    · have hz := Real.sq_sqrt h.le
      rw [if_pos (sign_pos h), eval_parts x _ D p hz]
      simp only [map_sub, map_pow, map_mul]
      have hb : sign (eval x B * Real.sqrt (eval x D)) = sign (eval x B) := by
        rw [sign_mul, sign_pos (Real.sqrt_pos.2 h), mul_one]
      have hsq : (eval x B * Real.sqrt (eval x D)) ^ 2 = eval x B ^ 2 * eval x D := by
        rw [mul_pow, hz]
      rw [← hb, ← hsq, addDecode_correct]
    · rw [if_neg (sign_eq_one_iff.not.mpr h), Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h),
        eval_extend_zero]
  | inv =>
    change (if sign (eval x D) = 0 then sign (eval x (coef p 0)) else sign (eval x (cleared D p))) =
      sign (eval (extend x (eval x D)⁻¹) p)
    by_cases h : eval x D = 0
    · rw [if_pos (sign_eq_zero_iff.mpr h), h, inv_zero, eval_extend_zero]
    · have hpos : 0 < eval x D ^ (2 * p.totalDegree) := by
        rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero h) _
      rw [if_neg (sign_eq_zero_iff.not.mpr h), eval_cleared x D p h, sign_mul, sign_pos hpos, mul_one]

private theorem vec5 {α : Type*} {P : α → Prop} {a b c d e : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) : ∀ j : Fin 5, P (![a,b,c,d,e] j) := by
  simpa only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.forall_fin_zero, and_true] using! And.intro ha ⟨hb,hc,hd,he⟩

/-- The linear weighted-degree factor for each output test. -/
theorem weight_tests_le (op : Op) (D : RPoly σ) (p : RPoly (Option σ)) (j : Fin 5) :
    1 + (op.tests D p j).totalDegree ≤ (2 * (1 + D.totalDegree)) * (1 + p.totalDegree) := by
  let A := part D p 0
  let B := part D p 1
  have ha : A.totalDegree ≤ p.totalDegree + p.totalDegree * D.totalDegree := degree_part _ _ 0
  have hb : B.totalDegree ≤ p.totalDegree + p.totalDegree * D.totalDegree := degree_part _ _ 1
  have hn : (A ^ 2 - B ^ 2 * D).totalDegree ≤
      2 * (p.totalDegree + p.totalDegree * D.totalDegree) + D.totalDegree := by
    apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · have := totalDegree_pow A 2; omega
    · have := totalDegree_mul (B ^ 2) D; have := totalDegree_pow B 2; omega
  let d := p.totalDegree
  let e := D.totalDegree
  let M := 2 * (d + d * e) + e
  have h₁ : d + d * e ≤ M := by dsimp only [M]; omega
  have h₂ : d + 2 * d * e ≤ M := by dsimp only [M]; rw [Nat.mul_assoc]; omega
  have hD : e ≤ M := Nat.le_add_left _ _
  have h0 := (totalDegree_coeff_optionEquivLeft_le ℝ σ p 0).trans
    ((Nat.le_add_right d (d * e)).trans h₁)
  have h : (op.tests D p j).totalDegree ≤ M := by
    cases op with
    | sqrt =>
      exact vec5 (P := fun q : RPoly σ => q.totalDegree ≤ M)
        hD h0 (ha.trans h₁) (hb.trans h₁) hn j
    | inv =>
      have hz : (0 : RPoly σ).totalDegree ≤ M := by simp
      exact vec5 (P := fun q : RPoly σ => q.totalDegree ≤ M)
        hD h0 ((degree_cleared D p).trans h₂) hz hz j
  apply (Nat.add_le_add_left h 1).trans
  change 1 + (2 * (d + d * e) + e) ≤ 2 * (1 + e) * (1 + d)
  nlinarith only [Nat.zero_le e]

end Op

/-- Substitution of polynomials of degree at most `b` multiplies total degree by at most `b`. -/
theorem totalDegree_bind₁_le {τ κ : Type*} (Y : τ → RPoly κ) {b : ℕ}
    (hY : ∀ i, (Y i).totalDegree ≤ b) (p : RPoly τ) :
    (bind₁ Y p).totalDegree ≤ b * p.totalDegree := by
  classical
  have hs : bind₁ Y p = ∑ s ∈ p.support, bind₁ Y (monomial s (coeff s p)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hs]
  apply (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro s hs
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, Nat.zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i ∈ s.support, s i * b := sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hY i))
    _ = (s.sum fun _ k => k) * b := (sum_mul ..).symm
    _ ≤ b * p.totalDegree := by rw [Nat.mul_comm b]; exact Nat.mul_le_mul_right b (le_totalDegree hs)

universe u

/-- The variable type after adjoining `n` scalars, most recent coordinate outermost. -/
abbrev Vars (σ : Type u) : ℕ → Type u
  | 0 => σ
  | n + 1 => Option (Vars σ n)

/-- A straight-line tower. In `snoc t op D`, `D` uses only the coordinates of `t`. -/
inductive Tower (σ : Type u) : ℕ → Type u where
  | base : Tower σ 0
  | snoc {n : ℕ} (t : Tower σ n) (op : Op) (D : RPoly (Vars σ n)) : Tower σ (n + 1)

/-- Index of a base test: one of five slots per level, newest level first. -/
abbrev Address (n : ℕ) := Fin n → Fin 5

namespace Tower

/-- Actual coordinates on the graph of the tower above `x`. -/
def point : {n : ℕ} → Tower σ n → (σ → ℝ) → Vars σ n → ℝ
  | _, .base, x => x
  | _, .snoc t op D, x =>
    let y := t.point x
    extend y (op.value (eval y D))

/-- Maximum total degree of an argument of a tower operation (zero for the empty tower). -/
def maxDegree : {n : ℕ} → Tower σ n → ℕ
  | _, .base => 0
  | _, .snoc t _ D => max t.maxDegree D.totalDegree

/-- The `5^n` base polynomials encoding the ternary sign of `p`. -/
def tests : {n : ℕ} → Tower σ n → RPoly (Vars σ n) → Address n → RPoly σ
  | _, .base, p, _ => p
  | _, .snoc t op D, p, a => t.tests (op.tests D p (a 0)) (Fin.tail a)

/-- Recover one sign from an array of base signs, without evaluating any polynomial. -/
def decode : {n : ℕ} → Tower σ n → (Address n → SignType) → SignType
  | _, .base, s => s Fin.elim0
  | _, .snoc t op _, s => op.decode (fun j => t.decode (fun a => s (Fin.cons j a)))

variable {n : ℕ}

/-- The base sign vector decodes to the sign of `p` at the point on the graph. -/
theorem decode_tests (t : Tower σ n) (p : RPoly (Vars σ n)) (x : σ → ℝ) :
    t.decode (fun a => sign (eval x (t.tests p a))) = sign (eval (t.point x) p) := by
  induction t with
  | base => rfl
  | snoc t op D ih =>
    simp only [decode, tests, Fin.cons_zero, Fin.tail_cons, ih, point]
    exact op.decode_tests D p (t.point x)

/-- Each base polynomial has weight at most `[2(1+d)]^n` times the original weight,
where `d` is any bound on the degrees of all tower arguments. -/
theorem weight_tests_le (t : Tower σ n) {d : ℕ} (hd : t.maxDegree ≤ d) (p : RPoly (Vars σ n))
    (a : Address n) : 1 + (t.tests p a).totalDegree ≤ (2 * (1 + d)) ^ n * (1 + p.totalDegree) := by
  induction t with
  | base => simp only [tests, pow_zero, one_mul]; exact le_rfl
  | @snoc n t op D ih =>
    obtain ⟨ht, hD⟩ := max_le_iff.mp hd
    have hstep := (op.weight_tests_le D p (a 0)).trans <|
      Nat.mul_le_mul_right (1 + p.totalDegree) <|
      Nat.mul_le_mul_left 2 (Nat.add_le_add_left hD 1)
    calc
      _ ≤ (2 * (1 + d)) ^ n * (1 + (op.tests D p (a 0)).totalDegree) :=
        ih ht _ (Fin.tail a)
      _ ≤ (2 * (1 + d)) ^ n * (2 * (1 + d) * (1 + p.totalDegree)) :=
        Nat.mul_le_mul_left _ hstep
      _ = _ := by rw [pow_succ]; ac_rfl

/-- Total cost of all base tests for **one** original polynomial. -/
theorem cost_tests_le (t : Tower σ n) {d : ℕ} (hd : t.maxDegree ≤ d) (p : RPoly (Vars σ n)) :
    (∑ a : Address n, (1 + (t.tests p a).totalDegree)) ≤ (10 * (1 + d)) ^ n * (1 + p.totalDegree) := by
  calc
    _ ≤ ∑ _a : Address n, (2 * (1 + d)) ^ n * (1 + p.totalDegree) :=
      sum_le_sum fun a _ => t.weight_tests_le hd p a
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_id]
      rw [← Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_assoc 5 2]

variable {ι : Type*}

/-- All base tests for an indexed family. The index type is fixed independently of the
polynomials, and is finite whenever `ι` is. -/
def family (t : Tower σ n) (P : ι → RPoly (Vars σ n)) (j : ι × Address n) : RPoly σ :=
  t.tests (P j.1) j.2

/-- Decode all the original signs from the signs of `family`. -/
def readFamily (t : Tower σ n) (s : ι × Address n → SignType) (i : ι) : SignType :=
  t.decode (fun a => s (i, a))

theorem readFamily_family (t : Tower σ n) (P : ι → RPoly (Vars σ n)) (x : σ → ℝ) :
    t.readFamily (fun j => sign (eval x (t.family P j))) = fun i => sign (eval (t.point x) (P i)) :=
  funext fun i => t.decode_tests (P i) x

/-- The desired coefficient-independent linear cost bound for any finite test family. -/
theorem cost_family_le [Fintype ι] (t : Tower σ n) {d : ℕ} (hd : t.maxDegree ≤ d)
    (P : ι → RPoly (Vars σ n)) :
    (∑ j : ι × Address n, (1 + (t.family P j).totalDegree)) ≤
      (10 * (1 + d)) ^ n * (Fintype.card ι + ∑ i : ι, (P i).totalDegree) := by
  calc
    _ = ∑ i : ι, ∑ a : Address n, (1 + (t.tests (P i) a).totalDegree) :=
      Fintype.sum_prod_type (fun j : ι × Address n => 1 + (t.family P j).totalDegree)
    _ ≤ ∑ i : ι, (10 * (1 + d)) ^ n * (1 + (P i).totalDegree) :=
      sum_le_sum fun i _ => t.cost_tests_le hd (P i)
    _ = _ := by rw [← mul_sum, sum_add_distrib]; simp

/-- Packaged finite-family sign elimination. `Q` consists entirely of polynomials on
`σ`, and `read` operates on ternary signs only. No finiteness assumption on `σ`,
coefficient bound, domain restriction, or generic-position hypothesis is needed. -/
theorem encode [Fintype ι] (t : Tower σ n) (P : ι → RPoly (Vars σ n)) :
    ∃ (Q : ι × Address n → RPoly σ) (read : (ι × Address n → SignType) → ι → SignType),
      (∀ x : σ → ℝ, read (fun j => sign (eval x (Q j))) = fun i => sign (eval (t.point x) (P i))) ∧
      (∑ j : ι × Address n, (1 + (Q j).totalDegree)) ≤
        (10 * (1 + t.maxDegree)) ^ n * (Fintype.card ι + ∑ i : ι, (P i).totalDegree) :=
  ⟨t.family P, t.readFamily, t.readFamily_family P, t.cost_family_le le_rfl P⟩

/-- Sign elimination for an ambient test family `P` pulled back by polynomial chart
coordinates `Y`. After adjoining the needed inverses, polynomial readouts also cover
rational outputs. The coefficient-independent cost is linear in the ambient test cost
when the tower format and the readout degrees `b` are bounded. -/
theorem encode_readout {τ : Type*} [Fintype ι] (t : Tower σ n) {d b : ℕ} (hd : t.maxDegree ≤ d)
    (Y : τ → RPoly (Vars σ n)) (hY : ∀ i, (Y i).totalDegree ≤ b) (P : ι → RPoly τ) :
    ∃ (Q : ι × Address n → RPoly σ) (read : (ι × Address n → SignType) → ι → SignType),
      (∀ x : σ → ℝ, read (fun j => sign (eval x (Q j))) =
        fun i => sign (eval (fun k => eval (t.point x) (Y k)) (P i))) ∧
      (∑ j : ι × Address n, (1 + (Q j).totalDegree)) ≤
        (10 * (1 + d)) ^ n * (Fintype.card ι + b * ∑ i : ι, (P i).totalDegree) := by
  let P' (i : ι) := bind₁ Y (P i)
  refine ⟨t.family P', t.readFamily, ?_, ?_⟩
  · intro x
    rw [t.readFamily_family]
    funext i
    exact congrArg sign (eval₂Hom_bind₁ (RingHom.id ℝ) (t.point x) Y (P i))
  · apply (t.cost_family_le hd P').trans
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    rw [mul_sum]
    exact sum_le_sum fun i _ => totalDegree_bind₁_le Y hY (P i)

end Tower
end SignRadical
