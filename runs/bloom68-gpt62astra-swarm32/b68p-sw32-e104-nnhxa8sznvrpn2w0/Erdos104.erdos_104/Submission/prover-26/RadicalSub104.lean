import Mathlib

/-!
# Denominator-cleared substitution with two square roots

`substCoeffs R S den F H` represents `(eval x den)^H.totalDegree * eval Y H`
in the ordered basis `1, u, v, u*v`, where `Y = imagePoint den F x u v`.
The representation is valid for either sign of either root, including zero roots.
It is constructed before choosing the point or the roots. `normPoly` eliminates
both roots by multiplying the four conjugates.
-/

noncomputable section

open MvPolynomial

namespace RadicalSub104

abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Point := Fin 2 → ℝ
abbrev Four := Fin 4 → Poly

/-- Evaluate coefficients in the order `1, u, v, u*v`. -/
def value (B : Four) (x : Point) (u v : ℝ) : ℝ :=
  eval x (B 0) + eval x (B 1) * u + eval x (B 2) * v + eval x (B 3) * u * v

/-- The two substituted coordinates, with their common denominator. -/
def imagePoint (den : Poly) (F : Fin 2 → Four) (x : Point) (u v : ℝ) : Point :=
  fun j => value (F j) x u v / eval x den

private def scalarFour (p : Poly) : Four := ![p, 0, 0, 0]

private def mulFour (R S : Poly) (A B : Four) : Four :=
  ![A 0 * B 0 + R * (A 1 * B 1) + S * (A 2 * B 2) + R * (S * (A 3 * B 3)),
    A 0 * B 1 + A 1 * B 0 + S * (A 2 * B 3) + S * (A 3 * B 2),
    A 0 * B 2 + A 2 * B 0 + R * (A 1 * B 3) + R * (A 3 * B 1),
    A 0 * B 3 + A 3 * B 0 + A 1 * B 2 + A 2 * B 1]

private theorem value_mulFour {R S : Poly} (A B : Four) {x : Point} {u v : ℝ}
    (hu : u ^ 2 = eval x R) (hv : v ^ 2 = eval x S) :
    value (mulFour R S A B) x u v = value A x u v * value B x u v := by
  simp [value, mulFour, ← hu, ← hv]
  ring

private theorem deg_add {p q : Poly} {D : ℕ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) : (p + q).totalDegree ≤ D :=
  (totalDegree_add ..).trans (max_le hp hq)

private theorem deg_mul {p q : Poly} {D E : ℕ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ E) : (p * q).totalDegree ≤ D + E :=
  (totalDegree_mul ..).trans (Nat.add_le_add hp hq)

private theorem degree_mulFour {R S : Poly} {A B : Four} {D L : ℕ}
    (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L)
    (hA : ∀ i, (A i).totalDegree ≤ D) (hB : ∀ i, (B i).totalDegree ≤ L) :
    ∀ i, (mulFour R S A B i).totalDegree ≤ D + 3 * L := by
  have ab (i j : Fin 4) := deg_mul (hA i) (hB j)
  have h₀ (i j : Fin 4) := (ab i j).trans (show D + L ≤ D + 3 * L by omega)
  have h₁ (i j : Fin 4) := (deg_mul hR (ab i j)).trans (show L + (D + L) ≤ D + 3 * L by omega)
  have h₂ (i j : Fin 4) := (deg_mul hS (ab i j)).trans (show L + (D + L) ≤ D + 3 * L by omega)
  have h₃ (i j : Fin 4) := (deg_mul hR (deg_mul hS (ab i j))).trans
    (show L + (L + (D + L)) ≤ D + 3 * L by omega)
  have add4 {p q r s : Poly} {T : ℕ} (hp : p.totalDegree ≤ T) (hq : q.totalDegree ≤ T)
      (hr : r.totalDegree ≤ T) (hs : s.totalDegree ≤ T) := deg_add (deg_add (deg_add hp hq) hr) hs
  intro i
  fin_cases i
  · exact add4 (h₀ 0 0) (h₁ 1 1) (h₂ 2 2) (h₃ 3 3)
  · exact add4 (h₀ 0 1) (h₀ 1 0) (h₂ 2 3) (h₂ 3 2)
  · exact add4 (h₀ 0 2) (h₀ 2 0) (h₁ 1 3) (h₁ 3 1)
  · exact add4 (h₀ 0 3) (h₀ 3 0) (h₀ 1 2) (h₀ 2 1)

/-- Start from `A` and multiply by `B` exactly `k` times. -/
private def accPow (R S : Poly) (B : Four) : ℕ → Four → Four
  | 0, A => A
  | k + 1, A => mulFour R S (accPow R S B k A) B

private theorem value_accPow {R S : Poly} (B A : Four) (k : ℕ) {x : Point} {u v : ℝ}
    (hu : u ^ 2 = eval x R) (hv : v ^ 2 = eval x S) :
    value (accPow R S B k A) x u v = value A x u v * value B x u v ^ k := by
  induction k with
  | zero => simp [accPow]
  | succ k ih => rw [accPow, value_mulFour _ _ hu hv, ih, pow_succ, mul_assoc]

private theorem degree_accPow {R S : Poly} {B A : Four} {L D : ℕ}
    (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L)
    (hB : ∀ i, (B i).totalDegree ≤ L) (hA : ∀ i, (A i).totalDegree ≤ D) (k : ℕ) :
    ∀ i, (accPow R S B k A i).totalDegree ≤ D + 3 * L * k := by
  induction k with
  | zero => simpa [accPow] using hA
  | succ k ih =>
    intro i
    exact (degree_mulFour hR hS ih hB i).trans_eq (by rw [Nat.mul_succ, Nat.add_assoc])

private def monoCoeffs (R S den : Poly) (F : Fin 2 → Four) (n : ℕ) (m : Fin 2 →₀ ℕ)
    (c : ℝ) : Four :=
  accPow R S (F 1) (m 1) (accPow R S (F 0) (m 0)
    (scalarFour (C c * den ^ (n - (m 0 + m 1)))))

/-- The four base-plane polynomials of the cleared substitution. No branch choices. -/
def substCoeffs (R S den : Poly) (F : Fin 2 → Four) (H : Poly) : Four :=
  fun i => ∑ m ∈ H.support, monoCoeffs R S den F H.totalDegree m (H.coeff m) i

/-- Constant inputs are unchanged in the scalar slot; all three radical slots vanish. -/
@[simp] theorem substCoeffs_C (R S den : Poly) (F : Fin 2 → Four) (c : ℝ) :
    substCoeffs R S den F (C c) = ![C c, 0, 0, 0] := by
  classical
  funext i
  by_cases hc : c = 0
  · subst c
    fin_cases i <;> simp [substCoeffs]
  · simp [substCoeffs, support_C, hc, monoCoeffs, accPow, scalarFour]

private theorem sum_exponents_le {H : Poly} {m : Fin 2 →₀ ℕ} (hm : m ∈ H.support) :
    m 0 + m 1 ≤ H.totalDegree := by
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using le_totalDegree hm

private theorem value_sum {ι : Type*} (s : Finset ι) (G : ι → Four) (x : Point) (u v : ℝ) :
    value (fun i => ∑ j ∈ s, G j i) x u v = ∑ j ∈ s, value (G j) x u v := by
  simp only [value, map_sum, Finset.sum_mul, Finset.sum_add_distrib]

private theorem clear_monomial (D c p q : ℝ) {a b n : ℕ} (hD : D ≠ 0) (h : a + b ≤ n) :
    D ^ n * (c * ((p / D) ^ a * (q / D) ^ b)) =
      c * D ^ (n - (a + b)) * p ^ a * q ^ b := by
  have he : D ^ n = D ^ (n - (a + b)) * (D ^ a * D ^ b) := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel h]
  rw [he, div_pow, div_pow]
  field_simp [hD]

/-- The clearing exponent is the actual total degree of `H`, also when `H` is constant. -/
theorem eval_substCoeffs (R S den : Poly) (F : Fin 2 → Four) (H : Poly) {x : Point} {u v : ℝ}
    (hu : u ^ 2 = eval x R) (hv : v ^ 2 = eval x S) (hd : eval x den ≠ 0) :
    eval x den ^ H.totalDegree * eval (imagePoint den F x u v) H =
      value (substCoeffs R S den F H) x u v := by
  classical
  unfold substCoeffs
  rw [eval_eq' (imagePoint den F x u v) H, Finset.mul_sum, value_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Fin.prod_univ_two, monoCoeffs, value_accPow _ _ _ hu hv, value_accPow _ _ _ hu hv]
  simpa [imagePoint, value, scalarFour] using
    clear_monomial (eval x den) (H.coeff m) (value (F 0) x u v) (value (F 1) x u v) hd
      (sum_exponents_le hm)

private theorem degree_monoCoeffs {R S den : Poly} {F : Fin 2 → Four} {L n : ℕ}
    (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L) (hd : den.totalDegree ≤ L)
    (hF : ∀ j i, (F j i).totalDegree ≤ L) {m : Fin 2 →₀ ℕ} (h : m 0 + m 1 ≤ n) (c : ℝ) :
    ∀ i, (monoCoeffs R S den F n m c i).totalDegree ≤ 3 * L * n := by
  let k := n - (m 0 + m 1)
  have hk : k + m 0 + m 1 = n := by dsimp [k]; omega
  have hp : (C c * den ^ k).totalDegree ≤ 3 * L * k := by
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    calc
      _ ≤ k * den.totalDegree := totalDegree_pow ..
      _ ≤ k * L := Nat.mul_le_mul_left _ hd
      _ = L * k := Nat.mul_comm ..
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hs (i : Fin 4) : (scalarFour (C c * den ^ k) i).totalDegree ≤ 3 * L * k := by
    fin_cases i <;> simp [scalarFour, hp]
  intro i
  calc
    _ ≤ 3 * L * k + 3 * L * m 0 + 3 * L * m 1 :=
      degree_accPow hR hS (hF 1) (degree_accPow hR hS (hF 0) hs (m 0)) (m 1) i
    _ = _ := by rw [← Nat.mul_add, ← Nat.mul_add, hk]

/-- In particular every coefficient has degree zero for a constant input `H`. -/
theorem totalDegree_substCoeffs {R S den : Poly} {F : Fin 2 → Four} (H : Poly) {L : ℕ}
    (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L) (hd : den.totalDegree ≤ L)
    (hF : ∀ j i, (F j i).totalDegree ≤ L) (i : Fin 4) :
    (substCoeffs R S den F H i).totalDegree ≤ 3 * L * H.totalDegree := by
  apply totalDegree_finsetSum_le
  intro m hm
  exact degree_monoCoeffs hR hS hd hF (sum_exponents_le hm) _ i

/-- Existential interface with the requested uniform `3*(L+1)*n` bound. -/
theorem exists_substCoeffs {R S den : Poly} {F : Fin 2 → Four} (H : Poly) {L : ℕ}
    (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L) (hd : den.totalDegree ≤ L)
    (hF : ∀ j i, (F j i).totalDegree ≤ L) :
    ∃ B : Four, (∀ (x : Point) (u v : ℝ), u ^ 2 = eval x R → v ^ 2 = eval x S →
      eval x den ≠ 0 → eval x den ^ H.totalDegree * eval (imagePoint den F x u v) H =
        value B x u v) ∧ ∀ i, (B i).totalDegree ≤ 3 * (L + 1) * H.totalDegree :=
  ⟨substCoeffs R S den F H, fun _ _ _ => eval_substCoeffs R S den F H,
    fun i => (totalDegree_substCoeffs H hR hS hd hF i).trans (Nat.mul_le_mul_right _ (by omega))⟩

-- First pair the two conjugates in `v`, obtaining `P + Q*u`.
private def normEven (R S : Poly) (B : Four) : Poly :=
  B 0 ^ 2 + R * B 1 ^ 2 - S * (B 2 ^ 2 + R * B 3 ^ 2)

private def normOdd (S : Poly) (B : Four) : Poly :=
  C 2 * (B 0 * B 1 - S * (B 2 * B 3))

/-- The four-conjugate norm, already a polynomial on the base plane. -/
def normPoly (R S : Poly) (B : Four) : Poly :=
  normEven R S B ^ 2 - R * normOdd S B ^ 2

/-- The product identity does not require that the roots or the conjugates be distinct. -/
theorem eval_normPoly {R S : Poly} (B : Four) {x : Point} {u v : ℝ}
    (hu : u ^ 2 = eval x R) (hv : v ^ 2 = eval x S) :
    eval x (normPoly R S B) = value B x u v * value B x u (-v) *
      value B x (-u) v * value B x (-u) (-v) := by
  simp [normPoly, normEven, normOdd, value, ← hu, ← hv]
  ring

/-- For a scalar the four factors coincide. In particular the norm stays constant on constant inputs. -/
@[simp] theorem normPoly_scalar (R S p : Poly) : normPoly R S ![p, 0, 0, 0] = p ^ 4 := by
  simp [normPoly, normEven, normOdd]
  ring

/-- A single point with all four factors nonzero certifies a nonzero norm polynomial. -/
theorem normPoly_ne_zero_of_values {R S : Poly} (B : Four) {x : Point} {u v : ℝ}
    (hu : u ^ 2 = eval x R) (hv : v ^ 2 = eval x S)
    (hpp : value B x u v ≠ 0) (hpm : value B x u (-v) ≠ 0)
    (hmp : value B x (-u) v ≠ 0) (hmm : value B x (-u) (-v) ≠ 0) : normPoly R S B ≠ 0 := by
  have h : eval x (normPoly R S B) ≠ 0 := by
    rw [eval_normPoly B hu hv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpp hpm) hmp) hmm
  exact fun hz => h (by rw [hz, map_zero])

private theorem deg_sq {p : Poly} {D : ℕ} (hp : p.totalDegree ≤ D) :
    (p ^ 2).totalDegree ≤ 2 * D :=
  (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hp)

private theorem deg_sub {p q : Poly} {D : ℕ} (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) :
    (p - q).totalDegree ≤ D := (totalDegree_sub ..).trans (max_le hp hq)

/-- Degree of the norm for any tuple with component degrees bounded by `D`. -/
theorem totalDegree_normPoly {R S : Poly} {B : Four} {L D : ℕ}
    (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L) (hB : ∀ i, (B i).totalDegree ≤ D) :
    (normPoly R S B).totalDegree ≤ 4 * D + 4 * L := by
  have pair (i j : Fin 4) : (B i ^ 2 + R * B j ^ 2).totalDegree ≤ 2 * D + L :=
    deg_add ((deg_sq (hB i)).trans (by omega)) ((deg_mul hR (deg_sq (hB j))).trans (by omega))
  have hp : (normEven R S B).totalDegree ≤ 2 * D + 2 * L :=
    deg_sub ((pair 0 1).trans (by omega)) ((deg_mul hS (pair 2 3)).trans (by omega))
  have bb (i j : Fin 4) : (B i * B j).totalDegree ≤ 2 * D :=
    (deg_mul (hB i) (hB j)).trans (by omega)
  have hq : (normOdd S B).totalDegree ≤ 2 * D + L := by
    unfold normOdd
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact deg_sub ((bb 0 1).trans (by omega)) ((deg_mul hS (bb 2 3)).trans (by omega))
  exact deg_sub ((deg_sq hp).trans (by omega)) ((deg_mul hR (deg_sq hq)).trans (by omega))

/-- Explicit bound for the base-plane carrier polynomial of a substitution. -/
theorem totalDegree_normPoly_substCoeffs {R S den : Poly} {F : Fin 2 → Four} (H : Poly) {L : ℕ}
    (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L) (hd : den.totalDegree ≤ L)
    (hF : ∀ j i, (F j i).totalDegree ≤ L) :
    (normPoly R S (substCoeffs R S den F H)).totalDegree ≤ 12 * L * H.totalDegree + 4 * L := by
  exact (totalDegree_normPoly hR hS (totalDegree_substCoeffs H hR hS hd hF)).trans_eq (by ring)

/-- A zero on any represented branch forces vanishing of the norm at the base point. -/
theorem eval_normPoly_substCoeffs_of_zero (R S den : Poly) (F : Fin 2 → Four) (H : Poly)
    {x : Point} {u v : ℝ} (hu : u ^ 2 = eval x R) (hv : v ^ 2 = eval x S) (hd : eval x den ≠ 0)
    (hH : eval (imagePoint den F x u v) H = 0) :
    eval x (normPoly R S (substCoeffs R S den F H)) = 0 := by
  rw [eval_normPoly _ hu hv, ← eval_substCoeffs R S den F H hu hv hd, hH]
  simp

end RadicalSub104
